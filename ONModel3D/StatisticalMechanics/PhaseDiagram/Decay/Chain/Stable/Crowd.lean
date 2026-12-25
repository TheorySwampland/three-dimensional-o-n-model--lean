module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Neutral

/-! The labels near two double labels, item 8 of decay-vanish.md, section four. Two labels of the
other sign near each double label have the coefficient `a`, and the limit of the polynomial is
`K + 4 a ^ 2 E + 4 α ^ 2 a ^ 4` against the reading `w` of the two labels of the same sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {L : ℕ}
  {p q : Space} {r : ℝ} {a : ℂ}

/-- The labels near the two points. -/
def crowd (a : ℂ) (p q : Space) : List (ℂ × Cell) :=
  column p [(a,1,false),(a,2,false)] ++ (column q [(1,3,false),(a,4,true),(a,5,true)] ++ [])

theorem good_crowd (h : Apart r p q) (hp : ‖p‖ < L) (hq : ‖q‖ < L) (κ κ' : Kind) (a : ℂ) :
    Good L (cells (crowd a p q) ++ ⟨p,6,.single true⟩ :: [⟨p,0,κ⟩,⟨q,0,κ'⟩]) := by
  have h1 := good_append (A := cells (crowd a p q) ++ [⟨p,6,.single true⟩]) (good_pair h hp hq κ κ')
    (by simp) (by simp [crowd,column,cells]) (by simp [crowd,column,cells,hp,hq])
  simpa only [List.append_assoc,List.singleton_append] using h1

theorem good_second (h : Apart r p q) (hp : ‖p‖ < L) (hq : ‖q‖ < L) (κ κ' : Kind) (a : ℂ) :
    Good L (cells (column q [(1,3,false),(a,4,true),(a,5,true)] ++ []) ++
      [⟨q,0,κ'⟩,⟨p,0,κ⟩]) := by
  have h1 := (good_crowd h hp hq κ κ' a).drop
  have h2 : Good L (cells (column q [(1,3,false),(a,4,true),(a,5,true)] ++ []) ++
      [⟨p,0,κ⟩,⟨q,0,κ'⟩]) := h1.sub ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _))
  exact h2.perm ((List.Perm.swap _ _ _).append_left _)

variable (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (H : Rule i j ν) (ha : Apart r p q)
  (hp : ‖p‖ < L) (hq : ‖q‖ < L)

include h hij H in
/-- The labels near the second point, against a content at the first one. -/
theorem crowd_second {T : List Cell} (a : ℂ)
    (hT : Good L (cells (column q [(1,3,false),(a,4,true),(a,5,true)] ++ []) ++
      ⟨q,0,.double false⟩ :: T)) (c : ℤ)
    (hc : (T.map fun x => x.kind.charge).sum = c) :
    Tendsto (fun x => gen i j ν L (column q [(1,3,false),(a,4,true),(a,5,true)] ++ [])
        (⟨q,0,.double false⟩ :: T) x -
      ((if c = 2 then (reading i j ν L (⟨q,0,.double false⟩ :: T) x : ℂ) else 0) +
        (if c = 1 then 2 * a * (reading i j ν L (⟨q,0,.residue true false⟩ :: T) x : ℂ) else 0) +
        (if c = 3 then (reading i j ν L (⟨q,0,.residue false false⟩ :: T) x : ℂ) else 0) +
        (if c = 0 then 2 * (coefficient i j ν x.2 : ℂ) * a ^ 2 * (reading i j ν L T x : ℂ) else 0)))
        near (𝓝 0) := by
  refine (column_double H hT (by simp) (by simp)).congr fun x => ?_
  have h1 (κ : Kind) (h2 : κ.charge + c ≠ 0) : reading i j ν L (⟨q,0,κ⟩ :: T) x = 0 :=
    reading_neutral h hij (by simpa [hc] using h2) x
  have h3 (h2 : c ≠ 0) : reading i j ν L T x = 0 := reading_neutral h hij (hc ▸ h2) x
  simp only [gen,Bool.not_false]
  have e1 : linear true [((1:ℂ),3,false),(a,4,true),(a,5,true)] = 2 * a := by
    simp [linear]
    ring
  have e2 : linear false [((1:ℂ),3,false),(a,4,true),(a,5,true)] = 1 := by simp [linear]
  have e3 : square true [((1:ℂ),3,false),(a,4,true),(a,5,true)] = a ^ 2 := by
    simp [square,linear]
    ring
  rw [e1,e2,e3,one_mul]
  congr 1
  have g1 : (if c = 2 then (reading i j ν L (⟨q,0,.double false⟩ :: T) x : ℂ) else 0) =
      reading i j ν L (⟨q,0,.double false⟩ :: T) x := by
    split_ifs with h2
    · rfl
    · rw [h1 _ (by simp only [Kind.charge]; simp; omega),Complex.ofReal_zero]
  have g2 : (if c = 1 then 2 * a * (reading i j ν L (⟨q,0,.residue true false⟩ :: T) x : ℂ) else 0) =
      2 * a * reading i j ν L (⟨q,0,.residue true false⟩ :: T) x := by
    split_ifs with h2
    · rfl
    · rw [h1 _ (by simp only [Kind.charge]; simp; omega),Complex.ofReal_zero,mul_zero]
  have g3 : (if c = 3 then (reading i j ν L (⟨q,0,.residue false false⟩ :: T) x : ℂ) else 0) =
      reading i j ν L (⟨q,0,.residue false false⟩ :: T) x := by
    split_ifs with h2
    · rfl
    · rw [h1 _ (by simp only [Kind.charge]; simp; omega),Complex.ofReal_zero]
  have g4 : (if c = 0 then 2 * (coefficient i j ν x.2 : ℂ) * a ^ 2 * (reading i j ν L T x : ℂ)
      else 0) = 2 * (coefficient i j ν x.2 : ℂ) * a ^ 2 * reading i j ν L T x := by
    split_ifs with h2
    · rfl
    · rw [h3 h2,Complex.ofReal_zero,mul_zero]
  rw [g1,g2,g3,g4]

include h hij H ha hp hq in
/-- One label of the same sign at the first point. -/
theorem crowd_label (a : ℂ) :
    Tendsto (fun x => gen i j ν L (crowd a p q)
      (⟨p,6,.single true⟩ :: [⟨p,0,.double true⟩,⟨q,0,.double false⟩]) x -
        (reading i j ν L [⟨q,0,.residue false false⟩,⟨p,0,.residue true true⟩] x : ℂ))
          near (𝓝 0) := by
  have h1 := gen_absorb H (good_crowd ha hp hq (.double true) (.double false) a) (by simp) rfl rfl rfl
  have h2 := (good_crowd ha hp hq (.residue true true) (.double false) a).drop
  have h3 := column_residue H (K := [(a,1,false),(a,2,false)])
    (S := column q [(1,3,false),(a,4,true),(a,5,true)] ++ []) h2 (by simp) (by simp [column])
  have h4 := crowd_second h hij H (T := [⟨p,0,.residue true true⟩]) a
    (good_second ha hp hq _ _ a) 3 (by simp [Kind.charge])
  have h5 := (h1.add h3).add h4
  rw [add_zero,add_zero] at h5
  refine h5.congr fun x => ?_
  rw [gen_perm (List.Perm.swap (⟨p,0,.residue true true⟩ : Cell) ⟨q,0,.double false⟩ [])]
  simp [Kind.factor,Cell.rest,Kind.rest,crowd]

include h hij H ha hp hq in
/-- The polynomial of the crowd. -/
theorem crowd_form (a : ℂ) :
    Tendsto (fun x => gen i j ν L (crowd a p q) [⟨p,0,.double true⟩,⟨q,0,.double false⟩] x -
      ((reading i j ν L [⟨q,0,.double false⟩,⟨p,0,.double true⟩] x : ℂ) +
        4 * a ^ 2 * (reading i j ν L [⟨q,0,.residue true false⟩,⟨p,0,.residue false true⟩] x : ℂ) +
        4 * (coefficient i j ν x.2 : ℂ) ^ 2 * a ^ 4)) near (𝓝 0) := by
  have h2 := (good_crowd ha hp hq (.double true) (.double false) a).drop
  have h3 := column_double H (K := [(a,1,false),(a,2,false)])
    (S := column q [(1,3,false),(a,4,true),(a,5,true)] ++ []) h2 (by simp) (by simp [column])
  have hs (κ : Kind) := good_second ha hp hq κ (.double false) a
  have h4 := crowd_second h hij H (T := [⟨p,0,.double true⟩]) a (hs _) 2 (by simp [Kind.charge])
  have h5 := crowd_second h hij H (T := [⟨p,0,.residue false true⟩]) a (hs _) 1
    (by simp [Kind.charge])
  have h6 := crowd_second h hij H (T := []) a
    ((hs (.double true)).sub ((List.Sublist.cons_cons _ (List.sublist_cons_self _ _)).append_left _)) 0 (by simp)
  have h7 := mul_small ((const_tame (2 * a ^ 2)).mul (coefficient_tame H.positive).ofReal) h6
  have h8 := ((h3.add h4).add ((h5.const_mul (2 * a)).trans_eq (by rw [mul_zero]))).add h7
  rw [add_zero,add_zero,add_zero] at h8
  refine h8.congr fun x => ?_
  have e1 : linear false [(a,1,false),(a,2,false)] = 2 * a := by
    simp [linear]
    ring
  have e2 : linear true [(a,1,false),(a,2,false)] = 0 := by simp [linear]
  have e3 : square false [(a,1,false),(a,2,false)] = a ^ 2 := by
    simp [square,linear]
    ring
  simp only [Bool.not_true]
  rw [gen_perm (S := column q [(1,3,false),(a,4,true),(a,5,true)] ++ [])
      (List.Perm.swap (⟨q,0,.double false⟩ : Cell) ⟨p,0,.double true⟩ []),
    gen_perm (S := column q [(1,3,false),(a,4,true),(a,5,true)] ++ [])
      (List.Perm.swap (⟨q,0,.double false⟩ : Cell) ⟨p,0,.residue false true⟩ [])]
  simp only [e1,e2,e3,reading_nil,crowd]
  norm_num
  ring

include h hij H ha hp hq in
/-- The inequality of the half plane in the limit. -/
theorem crowd_bound (h0 : 0 ≤ a.re) {η : ℝ} (hη : 0 < η) : ∀ᶠ x in near,
    -η ≤ reading i j ν L [⟨q,0,.residue false false⟩,⟨p,0,.residue true true⟩] x *
      (reading i j ν L [⟨q,0,.double false⟩,⟨p,0,.double true⟩] x + 4 * (a ^ 2).re *
        reading i j ν L [⟨q,0,.residue true false⟩,⟨p,0,.residue false true⟩] x +
          4 * coefficient i j ν x.2 ^ 2 * (a ^ 4).re) := by
  have h1 := small_conj (crowd_label h hij H ha hp hq a) (crowd_form h hij H ha hp hq a)
    (reading_tame H.expansion H.null H.constant H.positive H.bounded
      (good_pair ha.symm hq hp _ _)).ofReal
    (gen_tame H (good_crowd ha hp hq (.double true) (.double false) a).drop)
  have h2 := (Complex.continuous_re.tendsto 0).comp h1
  rw [Complex.zero_re] at h2
  filter_upwards [h2.eventually (gt_mem_nhds hη),near_pos] with x h3 h4
  have h5 := gen_label (L := L) (T := [⟨p,0,.double true⟩,⟨q,0,.double false⟩]) (S := crowd a p q)
    (c := p) (n := 6) (t := true) h hij h4 (by simp [Kind.Pure]) (by
      simp [crowd,column,h0])
  have h6 (w k e α : ℝ) (z u : ℂ) : ((w : ℂ) * conj ((k : ℂ) + 4 * z * (e : ℂ) +
      4 * (α : ℂ) ^ 2 * u)).re = w * (k + 4 * z.re * e + 4 * α ^ 2 * u.re) := by
    have h7 : (k : ℂ) + 4 * z * (e : ℂ) + 4 * (α : ℂ) ^ 2 * u =
        (k : ℂ) + ((4 * e : ℝ) : ℂ) * z + ((4 * α ^ 2 : ℝ) : ℂ) * u := by
      push_cast
      ring
    rw [h7,Complex.re_ofReal_mul,Complex.conj_re,Complex.add_re,Complex.add_re,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re]
    ring
  simp only [Function.comp_apply,Complex.sub_re] at h3
  rw [h6] at h3
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
