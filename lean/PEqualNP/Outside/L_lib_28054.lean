import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28054 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 10), (0, 80), (0, 94), (1, 19), (1, 44), (1, 48), (1, 88), (2, 64), (2, 66), (2, 74), (2, 85), (3, 47), (3, 50), (3, 63), (3, 75), (4, 51), (4, 61), (4, 64), (4, 78), (5, 12), (5, 13), (5, 56), (5, 65), (6, 11), (6, 20), (6, 53), (6, 73), (7, 8), (7, 80), (7, 92), (7, 97), (8, 24), (8, 25), (8, 55), (9, 17), (9, 23), (9, 28), (9, 30), (10, 22), (10, 54), (10, 75), (10, 93), (11, 39), (11, 52), (11, 92), (12, 47), (12, 90), (12, 96), (13, 35), (13, 96), (14, 19), (14, 44), (14, 49), (14, 60), (15, 27), (15, 38), (15, 45), (15, 82), (16, 24), (16, 68), (16, 79), (16, 87), (17, 54), (17, 77), (17, 93), (18, 22), (18, 47), (18, 75), (18, 96), (19, 80), (19, 97), (20, 52), (20, 59), (20, 86), (21, 35), (21, 49), (21, 58), (22, 69), (22, 84), (23, 35), (23, 88), (24, 41), (24, 76), (25, 39), (25, 76), (25, 92), (26, 29), (26, 38), (26, 45), (26, 70), (26, 76), (27, 62), (27, 68), (27, 91), (28, 48), (28, 77), (28, 88), (29, 32), (29, 66), (29, 85), (30, 35), (30, 54), (31, 35), (31, 44), (31, 88), (32, 35), (32, 45), (33, 62), (33, 77), (33, 91), (33, 93), (34, 49), (34, 58), (34, 60), (34, 89), (35, 36), (35, 42), (35, 46), (35, 56), (35, 67), (35, 69), (35, 74), (35, 79), (35, 81), (35, 84), (35, 85), (35, 87), (35, 95), (36, 39), (36, 52), (37, 53), (37, 60), (37, 73), (37, 89), (38, 63), (38, 91), (39, 46), (40, 61), (40, 64), (40, 74), (40, 81), (41, 55), (41, 62), (41, 68), (42, 45), (42, 82), (43, 54), (43, 77), (43, 89), (44, 67), (46, 76), (47, 83), (48, 72), (48, 97), (49, 67), (50, 57), (50, 70), (50, 83), (51, 57), (51, 71), (51, 83), (52, 95), (53, 59), (53, 78), (53, 80), (54, 69), (55, 72), (55, 97), (56, 86), (57, 64), (57, 66), (58, 61), (58, 81), (59, 65), (59, 71), (60, 80), (61, 89), (62, 72), (63, 70), (63, 94), (65, 86), (65, 90), (66, 70), (68, 82), (71, 78), (71, 90), (72, 77), (73, 80), (73, 92), (75, 94), (76, 87), (78, 89), (79, 82), (83, 90), (84, 96), (86, 95), (91, 94), (93, 94)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have mem_step : ∀ {a : Nat × Nat} {l : List (Nat × Nat)},
      (∀ x ∈ a :: l, col x.1 ≠ col x.2) → (col a.1 ≠ col a.2) ∧ (∀ x ∈ l, col x.1 ≠ col x.2) :=
    fun h => ⟨h _ (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩
  have ⟨he0, h⟩ := mem_step h
  replace he0 : col 0 ≠ col 10 := he0
  have ⟨he1, h⟩ := mem_step h
  replace he1 : col 0 ≠ col 80 := he1
  have ⟨he2, h⟩ := mem_step h
  replace he2 : col 0 ≠ col 94 := he2
  have ⟨he3, h⟩ := mem_step h
  replace he3 : col 1 ≠ col 19 := he3
  have ⟨he4, h⟩ := mem_step h
  replace he4 : col 1 ≠ col 44 := he4
  have ⟨he5, h⟩ := mem_step h
  replace he5 : col 1 ≠ col 48 := he5
  have ⟨he6, h⟩ := mem_step h
  replace he6 : col 1 ≠ col 88 := he6
  have ⟨he7, h⟩ := mem_step h
  replace he7 : col 2 ≠ col 64 := he7
  have ⟨he8, h⟩ := mem_step h
  replace he8 : col 2 ≠ col 66 := he8
  have ⟨he9, h⟩ := mem_step h
  replace he9 : col 2 ≠ col 74 := he9
  have ⟨he10, h⟩ := mem_step h
  replace he10 : col 2 ≠ col 85 := he10
  have ⟨he11, h⟩ := mem_step h
  replace he11 : col 3 ≠ col 47 := he11
  have ⟨he12, h⟩ := mem_step h
  replace he12 : col 3 ≠ col 50 := he12
  have ⟨he13, h⟩ := mem_step h
  replace he13 : col 3 ≠ col 63 := he13
  have ⟨he14, h⟩ := mem_step h
  replace he14 : col 3 ≠ col 75 := he14
  have ⟨he15, h⟩ := mem_step h
  replace he15 : col 4 ≠ col 51 := he15
  have ⟨he16, h⟩ := mem_step h
  replace he16 : col 4 ≠ col 61 := he16
  have ⟨he17, h⟩ := mem_step h
  replace he17 : col 4 ≠ col 64 := he17
  have ⟨he18, h⟩ := mem_step h
  replace he18 : col 4 ≠ col 78 := he18
  have ⟨he19, h⟩ := mem_step h
  replace he19 : col 5 ≠ col 12 := he19
  have ⟨he20, h⟩ := mem_step h
  replace he20 : col 5 ≠ col 13 := he20
  have ⟨he21, h⟩ := mem_step h
  replace he21 : col 5 ≠ col 56 := he21
  have ⟨he22, h⟩ := mem_step h
  replace he22 : col 5 ≠ col 65 := he22
  have ⟨he23, h⟩ := mem_step h
  replace he23 : col 6 ≠ col 11 := he23
  have ⟨he24, h⟩ := mem_step h
  replace he24 : col 6 ≠ col 20 := he24
  have ⟨he25, h⟩ := mem_step h
  replace he25 : col 6 ≠ col 53 := he25
  have ⟨he26, h⟩ := mem_step h
  replace he26 : col 6 ≠ col 73 := he26
  have ⟨he27, h⟩ := mem_step h
  replace he27 : col 7 ≠ col 8 := he27
  have ⟨he28, h⟩ := mem_step h
  replace he28 : col 7 ≠ col 80 := he28
  have ⟨he29, h⟩ := mem_step h
  replace he29 : col 7 ≠ col 92 := he29
  have ⟨he30, h⟩ := mem_step h
  replace he30 : col 7 ≠ col 97 := he30
  have ⟨he31, h⟩ := mem_step h
  replace he31 : col 8 ≠ col 24 := he31
  have ⟨he32, h⟩ := mem_step h
  replace he32 : col 8 ≠ col 25 := he32
  have ⟨he33, h⟩ := mem_step h
  replace he33 : col 8 ≠ col 55 := he33
  have ⟨he34, h⟩ := mem_step h
  replace he34 : col 9 ≠ col 17 := he34
  have ⟨he35, h⟩ := mem_step h
  replace he35 : col 9 ≠ col 23 := he35
  have ⟨he36, h⟩ := mem_step h
  replace he36 : col 9 ≠ col 28 := he36
  have ⟨he37, h⟩ := mem_step h
  replace he37 : col 9 ≠ col 30 := he37
  have ⟨he38, h⟩ := mem_step h
  replace he38 : col 10 ≠ col 22 := he38
  have ⟨he39, h⟩ := mem_step h
  replace he39 : col 10 ≠ col 54 := he39
  have ⟨he40, h⟩ := mem_step h
  replace he40 : col 10 ≠ col 75 := he40
  have ⟨he41, h⟩ := mem_step h
  replace he41 : col 10 ≠ col 93 := he41
  have ⟨he42, h⟩ := mem_step h
  replace he42 : col 11 ≠ col 39 := he42
  have ⟨he43, h⟩ := mem_step h
  replace he43 : col 11 ≠ col 52 := he43
  have ⟨he44, h⟩ := mem_step h
  replace he44 : col 11 ≠ col 92 := he44
  have ⟨he45, h⟩ := mem_step h
  replace he45 : col 12 ≠ col 47 := he45
  have ⟨he46, h⟩ := mem_step h
  replace he46 : col 12 ≠ col 90 := he46
  have ⟨he47, h⟩ := mem_step h
  replace he47 : col 12 ≠ col 96 := he47
  have ⟨he48, h⟩ := mem_step h
  replace he48 : col 13 ≠ col 35 := he48
  have ⟨he49, h⟩ := mem_step h
  replace he49 : col 13 ≠ col 96 := he49
  have ⟨he50, h⟩ := mem_step h
  replace he50 : col 14 ≠ col 19 := he50
  have ⟨he51, h⟩ := mem_step h
  replace he51 : col 14 ≠ col 44 := he51
  have ⟨he52, h⟩ := mem_step h
  replace he52 : col 14 ≠ col 49 := he52
  have ⟨he53, h⟩ := mem_step h
  replace he53 : col 14 ≠ col 60 := he53
  have ⟨he54, h⟩ := mem_step h
  replace he54 : col 15 ≠ col 27 := he54
  have ⟨he55, h⟩ := mem_step h
  replace he55 : col 15 ≠ col 38 := he55
  have ⟨he56, h⟩ := mem_step h
  replace he56 : col 15 ≠ col 45 := he56
  have ⟨he57, h⟩ := mem_step h
  replace he57 : col 15 ≠ col 82 := he57
  have ⟨he58, h⟩ := mem_step h
  replace he58 : col 16 ≠ col 24 := he58
  have ⟨he59, h⟩ := mem_step h
  replace he59 : col 16 ≠ col 68 := he59
  have ⟨he60, h⟩ := mem_step h
  replace he60 : col 16 ≠ col 79 := he60
  have ⟨he61, h⟩ := mem_step h
  replace he61 : col 16 ≠ col 87 := he61
  have ⟨he62, h⟩ := mem_step h
  replace he62 : col 17 ≠ col 54 := he62
  have ⟨he63, h⟩ := mem_step h
  replace he63 : col 17 ≠ col 77 := he63
  have ⟨he64, h⟩ := mem_step h
  replace he64 : col 17 ≠ col 93 := he64
  have ⟨he65, h⟩ := mem_step h
  replace he65 : col 18 ≠ col 22 := he65
  have ⟨he66, h⟩ := mem_step h
  replace he66 : col 18 ≠ col 47 := he66
  have ⟨he67, h⟩ := mem_step h
  replace he67 : col 18 ≠ col 75 := he67
  have ⟨he68, h⟩ := mem_step h
  replace he68 : col 18 ≠ col 96 := he68
  have ⟨he69, h⟩ := mem_step h
  replace he69 : col 19 ≠ col 80 := he69
  have ⟨he70, h⟩ := mem_step h
  replace he70 : col 19 ≠ col 97 := he70
  have ⟨he71, h⟩ := mem_step h
  replace he71 : col 20 ≠ col 52 := he71
  have ⟨he72, h⟩ := mem_step h
  replace he72 : col 20 ≠ col 59 := he72
  have ⟨he73, h⟩ := mem_step h
  replace he73 : col 20 ≠ col 86 := he73
  have ⟨he74, h⟩ := mem_step h
  replace he74 : col 21 ≠ col 35 := he74
  have ⟨he75, h⟩ := mem_step h
  replace he75 : col 21 ≠ col 49 := he75
  have ⟨he76, h⟩ := mem_step h
  replace he76 : col 21 ≠ col 58 := he76
  have ⟨he77, h⟩ := mem_step h
  replace he77 : col 22 ≠ col 69 := he77
  have ⟨he78, h⟩ := mem_step h
  replace he78 : col 22 ≠ col 84 := he78
  have ⟨he79, h⟩ := mem_step h
  replace he79 : col 23 ≠ col 35 := he79
  have ⟨he80, h⟩ := mem_step h
  replace he80 : col 23 ≠ col 88 := he80
  have ⟨he81, h⟩ := mem_step h
  replace he81 : col 24 ≠ col 41 := he81
  have ⟨he82, h⟩ := mem_step h
  replace he82 : col 24 ≠ col 76 := he82
  have ⟨he83, h⟩ := mem_step h
  replace he83 : col 25 ≠ col 39 := he83
  have ⟨he84, h⟩ := mem_step h
  replace he84 : col 25 ≠ col 76 := he84
  have ⟨he85, h⟩ := mem_step h
  replace he85 : col 25 ≠ col 92 := he85
  have ⟨he86, h⟩ := mem_step h
  replace he86 : col 26 ≠ col 29 := he86
  have ⟨he87, h⟩ := mem_step h
  replace he87 : col 26 ≠ col 38 := he87
  have ⟨he88, h⟩ := mem_step h
  replace he88 : col 26 ≠ col 45 := he88
  have ⟨he89, h⟩ := mem_step h
  replace he89 : col 26 ≠ col 70 := he89
  have ⟨he90, h⟩ := mem_step h
  replace he90 : col 26 ≠ col 76 := he90
  have ⟨he91, h⟩ := mem_step h
  replace he91 : col 27 ≠ col 62 := he91
  have ⟨he92, h⟩ := mem_step h
  replace he92 : col 27 ≠ col 68 := he92
  have ⟨he93, h⟩ := mem_step h
  replace he93 : col 27 ≠ col 91 := he93
  have ⟨he94, h⟩ := mem_step h
  replace he94 : col 28 ≠ col 48 := he94
  have ⟨he95, h⟩ := mem_step h
  replace he95 : col 28 ≠ col 77 := he95
  have ⟨he96, h⟩ := mem_step h
  replace he96 : col 28 ≠ col 88 := he96
  have ⟨he97, h⟩ := mem_step h
  replace he97 : col 29 ≠ col 32 := he97
  have ⟨he98, h⟩ := mem_step h
  replace he98 : col 29 ≠ col 66 := he98
  have ⟨he99, h⟩ := mem_step h
  replace he99 : col 29 ≠ col 85 := he99
  have ⟨he100, h⟩ := mem_step h
  replace he100 : col 30 ≠ col 35 := he100
  have ⟨he101, h⟩ := mem_step h
  replace he101 : col 30 ≠ col 54 := he101
  have ⟨he102, h⟩ := mem_step h
  replace he102 : col 31 ≠ col 35 := he102
  have ⟨he103, h⟩ := mem_step h
  replace he103 : col 31 ≠ col 44 := he103
  have ⟨he104, h⟩ := mem_step h
  replace he104 : col 31 ≠ col 88 := he104
  have ⟨he105, h⟩ := mem_step h
  replace he105 : col 32 ≠ col 35 := he105
  have ⟨he106, h⟩ := mem_step h
  replace he106 : col 32 ≠ col 45 := he106
  have ⟨he107, h⟩ := mem_step h
  replace he107 : col 33 ≠ col 62 := he107
  have ⟨he108, h⟩ := mem_step h
  replace he108 : col 33 ≠ col 77 := he108
  have ⟨he109, h⟩ := mem_step h
  replace he109 : col 33 ≠ col 91 := he109
  have ⟨he110, h⟩ := mem_step h
  replace he110 : col 33 ≠ col 93 := he110
  have ⟨he111, h⟩ := mem_step h
  replace he111 : col 34 ≠ col 49 := he111
  have ⟨he112, h⟩ := mem_step h
  replace he112 : col 34 ≠ col 58 := he112
  have ⟨he113, h⟩ := mem_step h
  replace he113 : col 34 ≠ col 60 := he113
  have ⟨he114, h⟩ := mem_step h
  replace he114 : col 34 ≠ col 89 := he114
  have ⟨he115, h⟩ := mem_step h
  replace he115 : col 35 ≠ col 36 := he115
  have ⟨he116, h⟩ := mem_step h
  replace he116 : col 35 ≠ col 42 := he116
  have ⟨he117, h⟩ := mem_step h
  replace he117 : col 35 ≠ col 46 := he117
  have ⟨he118, h⟩ := mem_step h
  replace he118 : col 35 ≠ col 56 := he118
  have ⟨he119, h⟩ := mem_step h
  replace he119 : col 35 ≠ col 67 := he119
  have ⟨he120, h⟩ := mem_step h
  replace he120 : col 35 ≠ col 69 := he120
  have ⟨he121, h⟩ := mem_step h
  replace he121 : col 35 ≠ col 74 := he121
  have ⟨he122, h⟩ := mem_step h
  replace he122 : col 35 ≠ col 79 := he122
  have ⟨he123, h⟩ := mem_step h
  replace he123 : col 35 ≠ col 81 := he123
  have ⟨he124, h⟩ := mem_step h
  replace he124 : col 35 ≠ col 84 := he124
  have ⟨he125, h⟩ := mem_step h
  replace he125 : col 35 ≠ col 85 := he125
  have ⟨he126, h⟩ := mem_step h
  replace he126 : col 35 ≠ col 87 := he126
  have ⟨he127, h⟩ := mem_step h
  replace he127 : col 35 ≠ col 95 := he127
  have ⟨he128, h⟩ := mem_step h
  replace he128 : col 36 ≠ col 39 := he128
  have ⟨he129, h⟩ := mem_step h
  replace he129 : col 36 ≠ col 52 := he129
  have ⟨he130, h⟩ := mem_step h
  replace he130 : col 37 ≠ col 53 := he130
  have ⟨he131, h⟩ := mem_step h
  replace he131 : col 37 ≠ col 60 := he131
  have ⟨he132, h⟩ := mem_step h
  replace he132 : col 37 ≠ col 73 := he132
  have ⟨he133, h⟩ := mem_step h
  replace he133 : col 37 ≠ col 89 := he133
  have ⟨he134, h⟩ := mem_step h
  replace he134 : col 38 ≠ col 63 := he134
  have ⟨he135, h⟩ := mem_step h
  replace he135 : col 38 ≠ col 91 := he135
  have ⟨he136, h⟩ := mem_step h
  replace he136 : col 39 ≠ col 46 := he136
  have ⟨he137, h⟩ := mem_step h
  replace he137 : col 40 ≠ col 61 := he137
  have ⟨he138, h⟩ := mem_step h
  replace he138 : col 40 ≠ col 64 := he138
  have ⟨he139, h⟩ := mem_step h
  replace he139 : col 40 ≠ col 74 := he139
  have ⟨he140, h⟩ := mem_step h
  replace he140 : col 40 ≠ col 81 := he140
  have ⟨he141, h⟩ := mem_step h
  replace he141 : col 41 ≠ col 55 := he141
  have ⟨he142, h⟩ := mem_step h
  replace he142 : col 41 ≠ col 62 := he142
  have ⟨he143, h⟩ := mem_step h
  replace he143 : col 41 ≠ col 68 := he143
  have ⟨he144, h⟩ := mem_step h
  replace he144 : col 42 ≠ col 45 := he144
  have ⟨he145, h⟩ := mem_step h
  replace he145 : col 42 ≠ col 82 := he145
  have ⟨he146, h⟩ := mem_step h
  replace he146 : col 43 ≠ col 54 := he146
  have ⟨he147, h⟩ := mem_step h
  replace he147 : col 43 ≠ col 77 := he147
  have ⟨he148, h⟩ := mem_step h
  replace he148 : col 43 ≠ col 89 := he148
  have ⟨he149, h⟩ := mem_step h
  replace he149 : col 44 ≠ col 67 := he149
  have ⟨he150, h⟩ := mem_step h
  replace he150 : col 46 ≠ col 76 := he150
  have ⟨he151, h⟩ := mem_step h
  replace he151 : col 47 ≠ col 83 := he151
  have ⟨he152, h⟩ := mem_step h
  replace he152 : col 48 ≠ col 72 := he152
  have ⟨he153, h⟩ := mem_step h
  replace he153 : col 48 ≠ col 97 := he153
  have ⟨he154, h⟩ := mem_step h
  replace he154 : col 49 ≠ col 67 := he154
  have ⟨he155, h⟩ := mem_step h
  replace he155 : col 50 ≠ col 57 := he155
  have ⟨he156, h⟩ := mem_step h
  replace he156 : col 50 ≠ col 70 := he156
  have ⟨he157, h⟩ := mem_step h
  replace he157 : col 50 ≠ col 83 := he157
  have ⟨he158, h⟩ := mem_step h
  replace he158 : col 51 ≠ col 57 := he158
  have ⟨he159, h⟩ := mem_step h
  replace he159 : col 51 ≠ col 71 := he159
  have ⟨he160, h⟩ := mem_step h
  replace he160 : col 51 ≠ col 83 := he160
  have ⟨he161, h⟩ := mem_step h
  replace he161 : col 52 ≠ col 95 := he161
  have ⟨he162, h⟩ := mem_step h
  replace he162 : col 53 ≠ col 59 := he162
  have ⟨he163, h⟩ := mem_step h
  replace he163 : col 53 ≠ col 78 := he163
  have ⟨he164, h⟩ := mem_step h
  replace he164 : col 53 ≠ col 80 := he164
  have ⟨he165, h⟩ := mem_step h
  replace he165 : col 54 ≠ col 69 := he165
  have ⟨he166, h⟩ := mem_step h
  replace he166 : col 55 ≠ col 72 := he166
  have ⟨he167, h⟩ := mem_step h
  replace he167 : col 55 ≠ col 97 := he167
  have ⟨he168, h⟩ := mem_step h
  replace he168 : col 56 ≠ col 86 := he168
  have ⟨he169, h⟩ := mem_step h
  replace he169 : col 57 ≠ col 64 := he169
  have ⟨he170, h⟩ := mem_step h
  replace he170 : col 57 ≠ col 66 := he170
  have ⟨he171, h⟩ := mem_step h
  replace he171 : col 58 ≠ col 61 := he171
  have ⟨he172, h⟩ := mem_step h
  replace he172 : col 58 ≠ col 81 := he172
  have ⟨he173, h⟩ := mem_step h
  replace he173 : col 59 ≠ col 65 := he173
  have ⟨he174, h⟩ := mem_step h
  replace he174 : col 59 ≠ col 71 := he174
  have ⟨he175, h⟩ := mem_step h
  replace he175 : col 60 ≠ col 80 := he175
  have ⟨he176, h⟩ := mem_step h
  replace he176 : col 61 ≠ col 89 := he176
  have ⟨he177, h⟩ := mem_step h
  replace he177 : col 62 ≠ col 72 := he177
  have ⟨he178, h⟩ := mem_step h
  replace he178 : col 63 ≠ col 70 := he178
  have ⟨he179, h⟩ := mem_step h
  replace he179 : col 63 ≠ col 94 := he179
  have ⟨he180, h⟩ := mem_step h
  replace he180 : col 65 ≠ col 86 := he180
  have ⟨he181, h⟩ := mem_step h
  replace he181 : col 65 ≠ col 90 := he181
  have ⟨he182, h⟩ := mem_step h
  replace he182 : col 66 ≠ col 70 := he182
  have ⟨he183, h⟩ := mem_step h
  replace he183 : col 68 ≠ col 82 := he183
  have ⟨he184, h⟩ := mem_step h
  replace he184 : col 71 ≠ col 78 := he184
  have ⟨he185, h⟩ := mem_step h
  replace he185 : col 71 ≠ col 90 := he185
  have ⟨he186, h⟩ := mem_step h
  replace he186 : col 72 ≠ col 77 := he186
  have ⟨he187, h⟩ := mem_step h
  replace he187 : col 73 ≠ col 80 := he187
  have ⟨he188, h⟩ := mem_step h
  replace he188 : col 73 ≠ col 92 := he188
  have ⟨he189, h⟩ := mem_step h
  replace he189 : col 75 ≠ col 94 := he189
  have ⟨he190, h⟩ := mem_step h
  replace he190 : col 76 ≠ col 87 := he190
  have ⟨he191, h⟩ := mem_step h
  replace he191 : col 78 ≠ col 89 := he191
  have ⟨he192, h⟩ := mem_step h
  replace he192 : col 79 ≠ col 82 := he192
  have ⟨he193, h⟩ := mem_step h
  replace he193 : col 83 ≠ col 90 := he193
  have ⟨he194, h⟩ := mem_step h
  replace he194 : col 84 ≠ col 96 := he194
  have ⟨he195, h⟩ := mem_step h
  replace he195 : col 86 ≠ col 95 := he195
  have ⟨he196, h⟩ := mem_step h
  replace he196 : col 91 ≠ col 94 := he196
  have ⟨he197, h⟩ := mem_step h
  replace he197 : col 93 ≠ col 94 := he197
  obtain ⟨S, F, two, anti, odd⟩ : ∃ S F : Fin 3 → Fin 3 → Int,
      (∀ a b c : Fin 3, a ≠ b → b ≠ c → S a b + S b c = F a c) ∧ (∀ a b : Fin 3, S a b + S b a = 0) ∧
      (∀ a b : Fin 3, a ≠ b → S a b % 2 = 1) :=
    ⟨fun a b => if b = a + 1 then 1 else if a = b + 1 then -1 else 0,
     fun a c => if a = c then 0 else if c = a + 1 then -2 else 2, by decide, by decide, by decide⟩
  have q1 : S (col 13) (col 35) + S (col 35) (col 56) = F (col 13) (col 56) := two _ _ _ he48 he118
  have q2 : S (col 13) (col 35) + S (col 35) (col 13) = 0 := anti _ _
  have q3 : S (col 56) (col 35) + S (col 35) (col 95) = F (col 56) (col 95) := two _ _ _ (Ne.symm he118) he127
  have q4 : S (col 56) (col 35) + S (col 35) (col 56) = 0 := anti _ _
  have q5 : S (col 95) (col 35) + S (col 35) (col 36) = F (col 95) (col 36) := two _ _ _ (Ne.symm he127) he115
  have q6 : S (col 95) (col 35) + S (col 35) (col 95) = 0 := anti _ _
  have q7 : S (col 36) (col 35) + S (col 35) (col 46) = F (col 36) (col 46) := two _ _ _ (Ne.symm he115) he117
  have q8 : S (col 36) (col 35) + S (col 35) (col 36) = 0 := anti _ _
  have q9 : S (col 46) (col 35) + S (col 35) (col 87) = F (col 46) (col 87) := two _ _ _ (Ne.symm he117) he126
  have q10 : S (col 46) (col 35) + S (col 35) (col 46) = 0 := anti _ _
  have q11 : S (col 87) (col 35) + S (col 35) (col 79) = F (col 87) (col 79) := two _ _ _ (Ne.symm he126) he122
  have q12 : S (col 87) (col 35) + S (col 35) (col 87) = 0 := anti _ _
  have q13 : S (col 79) (col 35) + S (col 35) (col 42) = F (col 79) (col 42) := two _ _ _ (Ne.symm he122) he116
  have q14 : S (col 79) (col 35) + S (col 35) (col 79) = 0 := anti _ _
  have q15 : S (col 42) (col 35) + S (col 35) (col 32) = F (col 42) (col 32) := two _ _ _ (Ne.symm he116) (Ne.symm he105)
  have q16 : S (col 42) (col 35) + S (col 35) (col 42) = 0 := anti _ _
  have q17 : S (col 32) (col 35) + S (col 35) (col 85) = F (col 32) (col 85) := two _ _ _ he105 he125
  have q18 : S (col 32) (col 35) + S (col 35) (col 32) = 0 := anti _ _
  have q19 : S (col 85) (col 35) + S (col 35) (col 74) = F (col 85) (col 74) := two _ _ _ (Ne.symm he125) he121
  have q20 : S (col 85) (col 35) + S (col 35) (col 85) = 0 := anti _ _
  have q21 : S (col 74) (col 35) + S (col 35) (col 81) = F (col 74) (col 81) := two _ _ _ (Ne.symm he121) he123
  have q22 : S (col 74) (col 35) + S (col 35) (col 74) = 0 := anti _ _
  have q23 : S (col 81) (col 35) + S (col 35) (col 21) = F (col 81) (col 21) := two _ _ _ (Ne.symm he123) (Ne.symm he74)
  have q24 : S (col 81) (col 35) + S (col 35) (col 81) = 0 := anti _ _
  have q25 : S (col 21) (col 35) + S (col 35) (col 67) = F (col 21) (col 67) := two _ _ _ he74 he119
  have q26 : S (col 21) (col 35) + S (col 35) (col 21) = 0 := anti _ _
  have q27 : S (col 67) (col 35) + S (col 35) (col 31) = F (col 67) (col 31) := two _ _ _ (Ne.symm he119) (Ne.symm he102)
  have q28 : S (col 67) (col 35) + S (col 35) (col 67) = 0 := anti _ _
  have q29 : S (col 31) (col 35) + S (col 35) (col 23) = F (col 31) (col 23) := two _ _ _ he102 (Ne.symm he79)
  have q30 : S (col 31) (col 35) + S (col 35) (col 31) = 0 := anti _ _
  have q31 : S (col 23) (col 35) + S (col 35) (col 30) = F (col 23) (col 30) := two _ _ _ he79 (Ne.symm he100)
  have q32 : S (col 23) (col 35) + S (col 35) (col 23) = 0 := anti _ _
  have q33 : S (col 30) (col 35) + S (col 35) (col 69) = F (col 30) (col 69) := two _ _ _ he100 he120
  have q34 : S (col 30) (col 35) + S (col 35) (col 30) = 0 := anti _ _
  have q35 : S (col 69) (col 35) + S (col 35) (col 84) = F (col 69) (col 84) := two _ _ _ (Ne.symm he120) he124
  have q36 : S (col 69) (col 35) + S (col 35) (col 69) = 0 := anti _ _
  have q37 : S (col 84) (col 35) + S (col 35) (col 13) = F (col 84) (col 13) := two _ _ _ (Ne.symm he124) (Ne.symm he48)
  have q38 : S (col 84) (col 35) + S (col 35) (col 84) = 0 := anti _ _
  have g0 : F (col 13) (col 56) + F (col 56) (col 95) + F (col 95) (col 36) + F (col 36) (col 46) + F (col 46) (col 87) + F (col 87) (col 79) + F (col 79) (col 42) + F (col 42) (col 32) + F (col 32) (col 85) + F (col 85) (col 74) + F (col 74) (col 81) + F (col 81) (col 21) + F (col 21) (col 67) + F (col 67) (col 31) + F (col 31) (col 23) + F (col 23) (col 30) + F (col 30) (col 69) + F (col 69) (col 84) + F (col 84) (col 13) = 0 := by omega
  clear q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 q32 q33 q34 q35 q36 q37 q38
  have q39 : S (col 13) (col 5) + S (col 5) (col 56) = F (col 13) (col 56) := two _ _ _ (Ne.symm he20) he21
  have q40 : S (col 5) (col 56) + S (col 56) (col 86) = F (col 5) (col 86) := two _ _ _ he21 he168
  have q41 : S (col 56) (col 86) + S (col 86) (col 95) = F (col 56) (col 95) := two _ _ _ he168 he195
  have q42 : S (col 86) (col 95) + S (col 95) (col 52) = F (col 86) (col 52) := two _ _ _ he195 (Ne.symm he161)
  have q43 : S (col 95) (col 52) + S (col 52) (col 36) = F (col 95) (col 36) := two _ _ _ (Ne.symm he161) (Ne.symm he129)
  have q44 : S (col 52) (col 36) + S (col 36) (col 39) = F (col 52) (col 39) := two _ _ _ (Ne.symm he129) he128
  have q45 : S (col 36) (col 39) + S (col 39) (col 46) = F (col 36) (col 46) := two _ _ _ he128 he136
  have q46 : S (col 39) (col 46) + S (col 46) (col 76) = F (col 39) (col 76) := two _ _ _ he136 he150
  have q47 : S (col 46) (col 76) + S (col 76) (col 87) = F (col 46) (col 87) := two _ _ _ he150 he190
  have q48 : S (col 76) (col 87) + S (col 87) (col 16) = F (col 76) (col 16) := two _ _ _ he190 (Ne.symm he61)
  have q49 : S (col 87) (col 16) + S (col 16) (col 79) = F (col 87) (col 79) := two _ _ _ (Ne.symm he61) he60
  have q50 : S (col 16) (col 79) + S (col 79) (col 82) = F (col 16) (col 82) := two _ _ _ he60 he192
  have q51 : S (col 79) (col 82) + S (col 82) (col 42) = F (col 79) (col 42) := two _ _ _ he192 (Ne.symm he145)
  have q52 : S (col 82) (col 42) + S (col 42) (col 45) = F (col 82) (col 45) := two _ _ _ (Ne.symm he145) he144
  have q53 : S (col 42) (col 45) + S (col 45) (col 32) = F (col 42) (col 32) := two _ _ _ he144 (Ne.symm he106)
  have q54 : S (col 45) (col 32) + S (col 32) (col 29) = F (col 45) (col 29) := two _ _ _ (Ne.symm he106) (Ne.symm he97)
  have q55 : S (col 32) (col 29) + S (col 29) (col 85) = F (col 32) (col 85) := two _ _ _ (Ne.symm he97) he99
  have q56 : S (col 29) (col 85) + S (col 85) (col 2) = F (col 29) (col 2) := two _ _ _ he99 (Ne.symm he10)
  have q57 : S (col 85) (col 2) + S (col 2) (col 74) = F (col 85) (col 74) := two _ _ _ (Ne.symm he10) he9
  have q58 : S (col 2) (col 74) + S (col 74) (col 40) = F (col 2) (col 40) := two _ _ _ he9 (Ne.symm he139)
  have q59 : S (col 74) (col 40) + S (col 40) (col 81) = F (col 74) (col 81) := two _ _ _ (Ne.symm he139) he140
  have q60 : S (col 40) (col 81) + S (col 81) (col 58) = F (col 40) (col 58) := two _ _ _ he140 (Ne.symm he172)
  have q61 : S (col 81) (col 58) + S (col 58) (col 21) = F (col 81) (col 21) := two _ _ _ (Ne.symm he172) (Ne.symm he76)
  have q62 : S (col 58) (col 21) + S (col 21) (col 49) = F (col 58) (col 49) := two _ _ _ (Ne.symm he76) he75
  have q63 : S (col 21) (col 49) + S (col 49) (col 67) = F (col 21) (col 67) := two _ _ _ he75 he154
  have q64 : S (col 49) (col 67) + S (col 67) (col 44) = F (col 49) (col 44) := two _ _ _ he154 (Ne.symm he149)
  have q65 : S (col 67) (col 44) + S (col 44) (col 31) = F (col 67) (col 31) := two _ _ _ (Ne.symm he149) (Ne.symm he103)
  have q66 : S (col 44) (col 31) + S (col 31) (col 88) = F (col 44) (col 88) := two _ _ _ (Ne.symm he103) he104
  have q67 : S (col 31) (col 88) + S (col 88) (col 23) = F (col 31) (col 23) := two _ _ _ he104 (Ne.symm he80)
  have q68 : S (col 88) (col 23) + S (col 23) (col 9) = F (col 88) (col 9) := two _ _ _ (Ne.symm he80) (Ne.symm he35)
  have q69 : S (col 23) (col 9) + S (col 9) (col 30) = F (col 23) (col 30) := two _ _ _ (Ne.symm he35) he37
  have q70 : S (col 9) (col 30) + S (col 30) (col 54) = F (col 9) (col 54) := two _ _ _ he37 he101
  have q71 : S (col 30) (col 54) + S (col 54) (col 69) = F (col 30) (col 69) := two _ _ _ he101 he165
  have q72 : S (col 54) (col 69) + S (col 69) (col 22) = F (col 54) (col 22) := two _ _ _ he165 (Ne.symm he77)
  have q73 : S (col 69) (col 22) + S (col 22) (col 84) = F (col 69) (col 84) := two _ _ _ (Ne.symm he77) he78
  have q74 : S (col 22) (col 84) + S (col 84) (col 96) = F (col 22) (col 96) := two _ _ _ he78 he194
  have q75 : S (col 84) (col 96) + S (col 96) (col 13) = F (col 84) (col 13) := two _ _ _ he194 (Ne.symm he49)
  have q76 : S (col 96) (col 13) + S (col 13) (col 5) = F (col 96) (col 5) := two _ _ _ (Ne.symm he49) (Ne.symm he20)
  have g1 : F (col 5) (col 86) + F (col 86) (col 52) + F (col 52) (col 39) + F (col 39) (col 76) + F (col 76) (col 16) + F (col 16) (col 82) + F (col 82) (col 45) + F (col 45) (col 29) + F (col 29) (col 2) + F (col 2) (col 40) + F (col 40) (col 58) + F (col 58) (col 49) + F (col 49) (col 44) + F (col 44) (col 88) + F (col 88) (col 9) + F (col 9) (col 54) + F (col 54) (col 22) + F (col 22) (col 96) + F (col 96) (col 5) = 0 := by omega
  clear q39 q40 q41 q42 q43 q44 q45 q46 q47 q48 q49 q50 q51 q52 q53 q54 q55 q56 q57 q58 q59 q60 q61 q62 q63 q64 q65 q66 q67 q68 q69 q70 q71 q72 q73 q74 q75 q76 g0
  have q77 : S (col 5) (col 65) + S (col 65) (col 86) = F (col 5) (col 86) := two _ _ _ he22 he180
  have q78 : S (col 65) (col 86) + S (col 86) (col 20) = F (col 65) (col 20) := two _ _ _ he180 (Ne.symm he73)
  have q79 : S (col 86) (col 20) + S (col 20) (col 52) = F (col 86) (col 52) := two _ _ _ (Ne.symm he73) he71
  have q80 : S (col 20) (col 52) + S (col 52) (col 11) = F (col 20) (col 11) := two _ _ _ he71 (Ne.symm he43)
  have q81 : S (col 52) (col 11) + S (col 11) (col 39) = F (col 52) (col 39) := two _ _ _ (Ne.symm he43) he42
  have q82 : S (col 11) (col 39) + S (col 39) (col 25) = F (col 11) (col 25) := two _ _ _ he42 (Ne.symm he83)
  have q83 : S (col 39) (col 25) + S (col 25) (col 76) = F (col 39) (col 76) := two _ _ _ (Ne.symm he83) he84
  have q84 : S (col 25) (col 76) + S (col 76) (col 24) = F (col 25) (col 24) := two _ _ _ he84 (Ne.symm he82)
  have q85 : S (col 76) (col 24) + S (col 24) (col 16) = F (col 76) (col 16) := two _ _ _ (Ne.symm he82) (Ne.symm he58)
  have q86 : S (col 24) (col 16) + S (col 16) (col 68) = F (col 24) (col 68) := two _ _ _ (Ne.symm he58) he59
  have q87 : S (col 16) (col 68) + S (col 68) (col 82) = F (col 16) (col 82) := two _ _ _ he59 he183
  have q88 : S (col 68) (col 82) + S (col 82) (col 15) = F (col 68) (col 15) := two _ _ _ he183 (Ne.symm he57)
  have q89 : S (col 82) (col 15) + S (col 15) (col 45) = F (col 82) (col 45) := two _ _ _ (Ne.symm he57) he56
  have q90 : S (col 15) (col 45) + S (col 45) (col 26) = F (col 15) (col 26) := two _ _ _ he56 (Ne.symm he88)
  have q91 : S (col 45) (col 26) + S (col 26) (col 29) = F (col 45) (col 29) := two _ _ _ (Ne.symm he88) he86
  have q92 : S (col 26) (col 29) + S (col 29) (col 66) = F (col 26) (col 66) := two _ _ _ he86 he98
  have q93 : S (col 29) (col 66) + S (col 66) (col 2) = F (col 29) (col 2) := two _ _ _ he98 (Ne.symm he8)
  have q94 : S (col 66) (col 2) + S (col 2) (col 64) = F (col 66) (col 64) := two _ _ _ (Ne.symm he8) he7
  have q95 : S (col 2) (col 64) + S (col 64) (col 40) = F (col 2) (col 40) := two _ _ _ he7 (Ne.symm he138)
  have q96 : S (col 64) (col 40) + S (col 40) (col 61) = F (col 64) (col 61) := two _ _ _ (Ne.symm he138) he137
  have q97 : S (col 40) (col 61) + S (col 61) (col 58) = F (col 40) (col 58) := two _ _ _ he137 (Ne.symm he171)
  have q98 : S (col 61) (col 58) + S (col 58) (col 34) = F (col 61) (col 34) := two _ _ _ (Ne.symm he171) (Ne.symm he112)
  have q99 : S (col 58) (col 34) + S (col 34) (col 49) = F (col 58) (col 49) := two _ _ _ (Ne.symm he112) he111
  have q100 : S (col 34) (col 49) + S (col 49) (col 14) = F (col 34) (col 14) := two _ _ _ he111 (Ne.symm he52)
  have q101 : S (col 49) (col 14) + S (col 14) (col 44) = F (col 49) (col 44) := two _ _ _ (Ne.symm he52) he51
  have q102 : S (col 14) (col 44) + S (col 44) (col 1) = F (col 14) (col 1) := two _ _ _ he51 (Ne.symm he4)
  have q103 : S (col 44) (col 1) + S (col 1) (col 88) = F (col 44) (col 88) := two _ _ _ (Ne.symm he4) he6
  have q104 : S (col 1) (col 88) + S (col 88) (col 28) = F (col 1) (col 28) := two _ _ _ he6 (Ne.symm he96)
  have q105 : S (col 88) (col 28) + S (col 28) (col 9) = F (col 88) (col 9) := two _ _ _ (Ne.symm he96) (Ne.symm he36)
  have q106 : S (col 28) (col 9) + S (col 9) (col 17) = F (col 28) (col 17) := two _ _ _ (Ne.symm he36) he34
  have q107 : S (col 9) (col 17) + S (col 17) (col 54) = F (col 9) (col 54) := two _ _ _ he34 he62
  have q108 : S (col 17) (col 54) + S (col 54) (col 10) = F (col 17) (col 10) := two _ _ _ he62 (Ne.symm he39)
  have q109 : S (col 54) (col 10) + S (col 10) (col 22) = F (col 54) (col 22) := two _ _ _ (Ne.symm he39) he38
  have q110 : S (col 10) (col 22) + S (col 22) (col 18) = F (col 10) (col 18) := two _ _ _ he38 (Ne.symm he65)
  have q111 : S (col 22) (col 18) + S (col 18) (col 96) = F (col 22) (col 96) := two _ _ _ (Ne.symm he65) he68
  have q112 : S (col 18) (col 96) + S (col 96) (col 12) = F (col 18) (col 12) := two _ _ _ he68 (Ne.symm he47)
  have q113 : S (col 96) (col 12) + S (col 12) (col 5) = F (col 96) (col 5) := two _ _ _ (Ne.symm he47) (Ne.symm he19)
  have q114 : S (col 12) (col 5) + S (col 5) (col 65) = F (col 12) (col 65) := two _ _ _ (Ne.symm he19) he22
  have g2 : F (col 65) (col 20) + F (col 20) (col 11) + F (col 11) (col 25) + F (col 25) (col 24) + F (col 24) (col 68) + F (col 68) (col 15) + F (col 15) (col 26) + F (col 26) (col 66) + F (col 66) (col 64) + F (col 64) (col 61) + F (col 61) (col 34) + F (col 34) (col 14) + F (col 14) (col 1) + F (col 1) (col 28) + F (col 28) (col 17) + F (col 17) (col 10) + F (col 10) (col 18) + F (col 18) (col 12) + F (col 12) (col 65) = 0 := by omega
  clear q77 q78 q79 q80 q81 q82 q83 q84 q85 q86 q87 q88 q89 q90 q91 q92 q93 q94 q95 q96 q97 q98 q99 q100 q101 q102 q103 q104 q105 q106 q107 q108 q109 q110 q111 q112 q113 q114 g1
  have q115 : S (col 65) (col 59) + S (col 59) (col 20) = F (col 65) (col 20) := two _ _ _ (Ne.symm he173) (Ne.symm he72)
  have q116 : S (col 59) (col 20) + S (col 20) (col 6) = F (col 59) (col 6) := two _ _ _ (Ne.symm he72) (Ne.symm he24)
  have q117 : S (col 20) (col 6) + S (col 6) (col 11) = F (col 20) (col 11) := two _ _ _ (Ne.symm he24) he23
  have q118 : S (col 6) (col 11) + S (col 11) (col 92) = F (col 6) (col 92) := two _ _ _ he23 he44
  have q119 : S (col 11) (col 92) + S (col 92) (col 25) = F (col 11) (col 25) := two _ _ _ he44 (Ne.symm he85)
  have q120 : S (col 92) (col 25) + S (col 25) (col 8) = F (col 92) (col 8) := two _ _ _ (Ne.symm he85) (Ne.symm he32)
  have q121 : S (col 25) (col 8) + S (col 8) (col 24) = F (col 25) (col 24) := two _ _ _ (Ne.symm he32) he31
  have q122 : S (col 8) (col 24) + S (col 24) (col 41) = F (col 8) (col 41) := two _ _ _ he31 he81
  have q123 : S (col 24) (col 41) + S (col 41) (col 68) = F (col 24) (col 68) := two _ _ _ he81 he143
  have q124 : S (col 41) (col 68) + S (col 68) (col 27) = F (col 41) (col 27) := two _ _ _ he143 (Ne.symm he92)
  have q125 : S (col 68) (col 27) + S (col 27) (col 15) = F (col 68) (col 15) := two _ _ _ (Ne.symm he92) (Ne.symm he54)
  have q126 : S (col 27) (col 15) + S (col 15) (col 38) = F (col 27) (col 38) := two _ _ _ (Ne.symm he54) he55
  have q127 : S (col 15) (col 38) + S (col 38) (col 26) = F (col 15) (col 26) := two _ _ _ he55 (Ne.symm he87)
  have q128 : S (col 38) (col 26) + S (col 26) (col 70) = F (col 38) (col 70) := two _ _ _ (Ne.symm he87) he89
  have q129 : S (col 26) (col 70) + S (col 70) (col 66) = F (col 26) (col 66) := two _ _ _ he89 (Ne.symm he182)
  have q130 : S (col 70) (col 66) + S (col 66) (col 57) = F (col 70) (col 57) := two _ _ _ (Ne.symm he182) (Ne.symm he170)
  have q131 : S (col 66) (col 57) + S (col 57) (col 64) = F (col 66) (col 64) := two _ _ _ (Ne.symm he170) he169
  have q132 : S (col 57) (col 64) + S (col 64) (col 4) = F (col 57) (col 4) := two _ _ _ he169 (Ne.symm he17)
  have q133 : S (col 64) (col 4) + S (col 4) (col 61) = F (col 64) (col 61) := two _ _ _ (Ne.symm he17) he16
  have q134 : S (col 4) (col 61) + S (col 61) (col 89) = F (col 4) (col 89) := two _ _ _ he16 he176
  have q135 : S (col 61) (col 89) + S (col 89) (col 34) = F (col 61) (col 34) := two _ _ _ he176 (Ne.symm he114)
  have q136 : S (col 89) (col 34) + S (col 34) (col 60) = F (col 89) (col 60) := two _ _ _ (Ne.symm he114) he113
  have q137 : S (col 34) (col 60) + S (col 60) (col 14) = F (col 34) (col 14) := two _ _ _ he113 (Ne.symm he53)
  have q138 : S (col 60) (col 14) + S (col 14) (col 19) = F (col 60) (col 19) := two _ _ _ (Ne.symm he53) he50
  have q139 : S (col 14) (col 19) + S (col 19) (col 1) = F (col 14) (col 1) := two _ _ _ he50 (Ne.symm he3)
  have q140 : S (col 19) (col 1) + S (col 1) (col 48) = F (col 19) (col 48) := two _ _ _ (Ne.symm he3) he5
  have q141 : S (col 1) (col 48) + S (col 48) (col 28) = F (col 1) (col 28) := two _ _ _ he5 (Ne.symm he94)
  have q142 : S (col 48) (col 28) + S (col 28) (col 77) = F (col 48) (col 77) := two _ _ _ (Ne.symm he94) he95
  have q143 : S (col 28) (col 77) + S (col 77) (col 17) = F (col 28) (col 17) := two _ _ _ he95 (Ne.symm he63)
  have q144 : S (col 77) (col 17) + S (col 17) (col 93) = F (col 77) (col 93) := two _ _ _ (Ne.symm he63) he64
  have q145 : S (col 17) (col 93) + S (col 93) (col 10) = F (col 17) (col 10) := two _ _ _ he64 (Ne.symm he41)
  have q146 : S (col 93) (col 10) + S (col 10) (col 75) = F (col 93) (col 75) := two _ _ _ (Ne.symm he41) he40
  have q147 : S (col 10) (col 75) + S (col 75) (col 18) = F (col 10) (col 18) := two _ _ _ he40 (Ne.symm he67)
  have q148 : S (col 75) (col 18) + S (col 18) (col 47) = F (col 75) (col 47) := two _ _ _ (Ne.symm he67) he66
  have q149 : S (col 18) (col 47) + S (col 47) (col 12) = F (col 18) (col 12) := two _ _ _ he66 (Ne.symm he45)
  have q150 : S (col 47) (col 12) + S (col 12) (col 90) = F (col 47) (col 90) := two _ _ _ (Ne.symm he45) he46
  have q151 : S (col 12) (col 90) + S (col 90) (col 65) = F (col 12) (col 65) := two _ _ _ he46 (Ne.symm he181)
  have q152 : S (col 90) (col 65) + S (col 65) (col 59) = F (col 90) (col 59) := two _ _ _ (Ne.symm he181) (Ne.symm he173)
  have g3 : F (col 59) (col 6) + F (col 6) (col 92) + F (col 92) (col 8) + F (col 8) (col 41) + F (col 41) (col 27) + F (col 27) (col 38) + F (col 38) (col 70) + F (col 70) (col 57) + F (col 57) (col 4) + F (col 4) (col 89) + F (col 89) (col 60) + F (col 60) (col 19) + F (col 19) (col 48) + F (col 48) (col 77) + F (col 77) (col 93) + F (col 93) (col 75) + F (col 75) (col 47) + F (col 47) (col 90) + F (col 90) (col 59) = 0 := by omega
  clear q115 q116 q117 q118 q119 q120 q121 q122 q123 q124 q125 q126 q127 q128 q129 q130 q131 q132 q133 q134 q135 q136 q137 q138 q139 q140 q141 q142 q143 q144 q145 q146 q147 q148 q149 q150 q151 q152 g2
  have q153 : S (col 59) (col 53) + S (col 53) (col 6) = F (col 59) (col 6) := two _ _ _ (Ne.symm he162) (Ne.symm he25)
  have q154 : S (col 53) (col 6) + S (col 6) (col 73) = F (col 53) (col 73) := two _ _ _ (Ne.symm he25) he26
  have q155 : S (col 6) (col 73) + S (col 73) (col 92) = F (col 6) (col 92) := two _ _ _ he26 he188
  have q156 : S (col 73) (col 92) + S (col 92) (col 7) = F (col 73) (col 7) := two _ _ _ he188 (Ne.symm he29)
  have q157 : S (col 92) (col 7) + S (col 7) (col 8) = F (col 92) (col 8) := two _ _ _ (Ne.symm he29) he27
  have q158 : S (col 7) (col 8) + S (col 8) (col 55) = F (col 7) (col 55) := two _ _ _ he27 he33
  have q159 : S (col 8) (col 55) + S (col 55) (col 41) = F (col 8) (col 41) := two _ _ _ he33 (Ne.symm he141)
  have q160 : S (col 55) (col 41) + S (col 41) (col 62) = F (col 55) (col 62) := two _ _ _ (Ne.symm he141) he142
  have q161 : S (col 41) (col 62) + S (col 62) (col 27) = F (col 41) (col 27) := two _ _ _ he142 (Ne.symm he91)
  have q162 : S (col 62) (col 27) + S (col 27) (col 91) = F (col 62) (col 91) := two _ _ _ (Ne.symm he91) he93
  have q163 : S (col 27) (col 91) + S (col 91) (col 38) = F (col 27) (col 38) := two _ _ _ he93 (Ne.symm he135)
  have q164 : S (col 91) (col 38) + S (col 38) (col 63) = F (col 91) (col 63) := two _ _ _ (Ne.symm he135) he134
  have q165 : S (col 38) (col 63) + S (col 63) (col 70) = F (col 38) (col 70) := two _ _ _ he134 he178
  have q166 : S (col 63) (col 70) + S (col 70) (col 50) = F (col 63) (col 50) := two _ _ _ he178 (Ne.symm he156)
  have q167 : S (col 70) (col 50) + S (col 50) (col 57) = F (col 70) (col 57) := two _ _ _ (Ne.symm he156) he155
  have q168 : S (col 50) (col 57) + S (col 57) (col 51) = F (col 50) (col 51) := two _ _ _ he155 (Ne.symm he158)
  have q169 : S (col 57) (col 51) + S (col 51) (col 4) = F (col 57) (col 4) := two _ _ _ (Ne.symm he158) (Ne.symm he15)
  have q170 : S (col 51) (col 4) + S (col 4) (col 78) = F (col 51) (col 78) := two _ _ _ (Ne.symm he15) he18
  have q171 : S (col 4) (col 78) + S (col 78) (col 89) = F (col 4) (col 89) := two _ _ _ he18 he191
  have q172 : S (col 78) (col 89) + S (col 89) (col 37) = F (col 78) (col 37) := two _ _ _ he191 (Ne.symm he133)
  have q173 : S (col 89) (col 37) + S (col 37) (col 60) = F (col 89) (col 60) := two _ _ _ (Ne.symm he133) he131
  have q174 : S (col 37) (col 60) + S (col 60) (col 80) = F (col 37) (col 80) := two _ _ _ he131 he175
  have q175 : S (col 60) (col 80) + S (col 80) (col 19) = F (col 60) (col 19) := two _ _ _ he175 (Ne.symm he69)
  have q176 : S (col 80) (col 19) + S (col 19) (col 97) = F (col 80) (col 97) := two _ _ _ (Ne.symm he69) he70
  have q177 : S (col 19) (col 97) + S (col 97) (col 48) = F (col 19) (col 48) := two _ _ _ he70 (Ne.symm he153)
  have q178 : S (col 97) (col 48) + S (col 48) (col 72) = F (col 97) (col 72) := two _ _ _ (Ne.symm he153) he152
  have q179 : S (col 48) (col 72) + S (col 72) (col 77) = F (col 48) (col 77) := two _ _ _ he152 he186
  have q180 : S (col 72) (col 77) + S (col 77) (col 33) = F (col 72) (col 33) := two _ _ _ he186 (Ne.symm he108)
  have q181 : S (col 77) (col 33) + S (col 33) (col 93) = F (col 77) (col 93) := two _ _ _ (Ne.symm he108) he110
  have q182 : S (col 33) (col 93) + S (col 93) (col 94) = F (col 33) (col 94) := two _ _ _ he110 he197
  have q183 : S (col 93) (col 94) + S (col 94) (col 75) = F (col 93) (col 75) := two _ _ _ he197 (Ne.symm he189)
  have q184 : S (col 94) (col 75) + S (col 75) (col 3) = F (col 94) (col 3) := two _ _ _ (Ne.symm he189) (Ne.symm he14)
  have q185 : S (col 75) (col 3) + S (col 3) (col 47) = F (col 75) (col 47) := two _ _ _ (Ne.symm he14) he11
  have q186 : S (col 3) (col 47) + S (col 47) (col 83) = F (col 3) (col 83) := two _ _ _ he11 he151
  have q187 : S (col 47) (col 83) + S (col 83) (col 90) = F (col 47) (col 90) := two _ _ _ he151 he193
  have q188 : S (col 83) (col 90) + S (col 90) (col 71) = F (col 83) (col 71) := two _ _ _ he193 (Ne.symm he185)
  have q189 : S (col 90) (col 71) + S (col 71) (col 59) = F (col 90) (col 59) := two _ _ _ (Ne.symm he185) (Ne.symm he174)
  have q190 : S (col 71) (col 59) + S (col 59) (col 53) = F (col 71) (col 53) := two _ _ _ (Ne.symm he174) (Ne.symm he162)
  have g4 : F (col 53) (col 73) + F (col 73) (col 7) + F (col 7) (col 55) + F (col 55) (col 62) + F (col 62) (col 91) + F (col 91) (col 63) + F (col 63) (col 50) + F (col 50) (col 51) + F (col 51) (col 78) + F (col 78) (col 37) + F (col 37) (col 80) + F (col 80) (col 97) + F (col 97) (col 72) + F (col 72) (col 33) + F (col 33) (col 94) + F (col 94) (col 3) + F (col 3) (col 83) + F (col 83) (col 71) + F (col 71) (col 53) = 0 := by omega
  clear q153 q154 q155 q156 q157 q158 q159 q160 q161 q162 q163 q164 q165 q166 q167 q168 q169 q170 q171 q172 q173 q174 q175 q176 q177 q178 q179 q180 q181 q182 q183 q184 q185 q186 q187 q188 q189 q190 g3
  have q191 : S (col 53) (col 37) + S (col 37) (col 73) = F (col 53) (col 73) := two _ _ _ (Ne.symm he130) he132
  have q192 : S (col 53) (col 37) % 2 = 1 := odd _ _ (Ne.symm he130)
  have q193 : S (col 73) (col 80) + S (col 80) (col 7) = F (col 73) (col 7) := two _ _ _ he187 (Ne.symm he28)
  have q194 : S (col 73) (col 80) % 2 = 1 := odd _ _ he187
  have q195 : S (col 7) (col 97) + S (col 97) (col 55) = F (col 7) (col 55) := two _ _ _ he30 (Ne.symm he167)
  have q196 : S (col 7) (col 97) % 2 = 1 := odd _ _ he30
  have q197 : S (col 55) (col 72) + S (col 72) (col 62) = F (col 55) (col 62) := two _ _ _ he166 (Ne.symm he177)
  have q198 : S (col 55) (col 72) % 2 = 1 := odd _ _ he166
  have q199 : S (col 62) (col 33) + S (col 33) (col 91) = F (col 62) (col 91) := two _ _ _ (Ne.symm he107) he109
  have q200 : S (col 62) (col 33) % 2 = 1 := odd _ _ (Ne.symm he107)
  have q201 : S (col 91) (col 94) + S (col 94) (col 63) = F (col 91) (col 63) := two _ _ _ he196 (Ne.symm he179)
  have q202 : S (col 91) (col 94) % 2 = 1 := odd _ _ he196
  have q203 : S (col 63) (col 3) + S (col 3) (col 50) = F (col 63) (col 50) := two _ _ _ (Ne.symm he13) he12
  have q204 : S (col 63) (col 3) % 2 = 1 := odd _ _ (Ne.symm he13)
  have q205 : S (col 50) (col 83) + S (col 83) (col 51) = F (col 50) (col 51) := two _ _ _ he157 (Ne.symm he160)
  have q206 : S (col 50) (col 83) % 2 = 1 := odd _ _ he157
  have q207 : S (col 51) (col 71) + S (col 71) (col 78) = F (col 51) (col 78) := two _ _ _ he159 he184
  have q208 : S (col 51) (col 71) % 2 = 1 := odd _ _ he159
  have q209 : S (col 78) (col 53) + S (col 53) (col 37) = F (col 78) (col 37) := two _ _ _ (Ne.symm he163) (Ne.symm he130)
  have q210 : S (col 78) (col 53) % 2 = 1 := odd _ _ (Ne.symm he163)
  have q211 : S (col 37) (col 73) + S (col 73) (col 80) = F (col 37) (col 80) := two _ _ _ he132 he187
  have q212 : S (col 37) (col 73) % 2 = 1 := odd _ _ he132
  have q213 : S (col 80) (col 7) + S (col 7) (col 97) = F (col 80) (col 97) := two _ _ _ (Ne.symm he28) he30
  have q214 : S (col 80) (col 7) % 2 = 1 := odd _ _ (Ne.symm he28)
  have q215 : S (col 97) (col 55) + S (col 55) (col 72) = F (col 97) (col 72) := two _ _ _ (Ne.symm he167) he166
  have q216 : S (col 97) (col 55) % 2 = 1 := odd _ _ (Ne.symm he167)
  have q217 : S (col 72) (col 62) + S (col 62) (col 33) = F (col 72) (col 33) := two _ _ _ (Ne.symm he177) (Ne.symm he107)
  have q218 : S (col 72) (col 62) % 2 = 1 := odd _ _ (Ne.symm he177)
  have q219 : S (col 33) (col 91) + S (col 91) (col 94) = F (col 33) (col 94) := two _ _ _ he109 he196
  have q220 : S (col 33) (col 91) % 2 = 1 := odd _ _ he109
  have q221 : S (col 94) (col 63) + S (col 63) (col 3) = F (col 94) (col 3) := two _ _ _ (Ne.symm he179) (Ne.symm he13)
  have q222 : S (col 94) (col 63) % 2 = 1 := odd _ _ (Ne.symm he179)
  have q223 : S (col 3) (col 50) + S (col 50) (col 83) = F (col 3) (col 83) := two _ _ _ he12 he157
  have q224 : S (col 3) (col 50) % 2 = 1 := odd _ _ he12
  have q225 : S (col 83) (col 51) + S (col 51) (col 71) = F (col 83) (col 71) := two _ _ _ (Ne.symm he160) he159
  have q226 : S (col 83) (col 51) % 2 = 1 := odd _ _ (Ne.symm he160)
  have q227 : S (col 71) (col 78) + S (col 78) (col 53) = F (col 71) (col 53) := two _ _ _ he184 (Ne.symm he163)
  have q228 : S (col 71) (col 78) % 2 = 1 := odd _ _ he184
  omega
