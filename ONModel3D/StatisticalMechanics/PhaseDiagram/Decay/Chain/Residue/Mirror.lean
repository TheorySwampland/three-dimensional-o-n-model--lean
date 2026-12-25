module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Four

/-! The labels at the mirror images of sites are, up to one step of the lattice, the labels at
the images of the points, and words of labels do not see this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {K : Fin n → Bool × Bool} {a : Fin 3} {m : ℝ} {p q x y : Space}

/-- The mirror image in the plane at height `m` on the axis `a`. -/
def image (a : Fin 3) (m : ℝ) (p : Space) : Space := slide p a (2 * (m - p a))

theorem image_self (a : Fin 3) (m : ℝ) (p : Space) : image a m p a = 2 * m - p a := by
  rw [image,slide_self]
  ring

/-- The height of the mirror in the lattice. -/
def pane (m : ℝ) (R : ℕ) : ℤ := ⌊2 * m * R⌋

theorem mirror_site (a : Fin 3) (m : ℝ) (p : Space) (R : ℕ) : ∃ t : Fin 2,
    (Normal.axis a).mirror (pane m R) (corner R p) =
      corner R (image a m p) + Pi.single a ((t : ℕ) : ℤ) := by
  let A := (R:ℝ) * p a
  let B := (R:ℝ) * image a m p a
  have h1 : 2 * m * R = A + B := by
    simp only [A,B,image_self]
    ring
  have h2 := Int.le_floor_add A B
  have h3 := Int.le_floor_add_floor A B
  have h4 : ∃ t : Fin 2, pane m R - ⌊A⌋ = ⌊B⌋ + ((t : ℕ) : ℤ) := by
    rw [pane,h1]
    rcases (by omega : ⌊A + B⌋ = ⌊A⌋ + ⌊B⌋ ∨ ⌊A + B⌋ = ⌊A⌋ + ⌊B⌋ + 1) with h | h
    · exact ⟨0,by rw [h]; simp⟩
    · exact ⟨1,by rw [h]; simp; ring⟩
  obtain ⟨t,ht⟩ := h4
  refine ⟨t,funext fun l => ?_⟩
  change mirrorPerm a (pane m R) (corner R p) l = _
  rw [mirrorPerm_apply,Pi.add_apply]
  by_cases hl : l = a
  · subst hl
    rw [ite_eq_left rfl,Pi.single_eq_same]
    exact ht
  · rw [ite_eq_right hl,Pi.single_eq_of_ne hl,add_zero]
    simp only [corner,image,slide,ite_eq_right hl]

theorem row_shift (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    {c : Fin n → Space} (hc : ∀ l l', l ≠ l' → c l a ≠ c l' a) (t : ℕ → Fin n → Fin 2)
    (ht : ∀ R l, (K l).1 = true → t R l = 0) :
    Tendsto (fun R => mean i j ν R (row K (spots c (fun l => Pi.single a ((t R l : ℕ) : ℤ)) R)) -
      mean i j ν R (row K (spots c 0 R))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have h1 : ∀ᶠ R in atTop, ∀ τ : Fin n → Fin 2, (∀ l, (K l).1 = true → τ l = 0) →
      dist (mean i j ν R (row K (spots c (fun l => Pi.single a ((τ l : ℕ) : ℤ)) R)) -
        mean i j ν R (row K (spots c 0 R))) 0 < η := eventually_all.mpr fun τ => by
    by_cases hτ : ∀ l, (K l).1 = true → τ l = 0
    · filter_upwards [Metric.tendsto_nhds.mp (row_move h hij hf hc 0
        (fun l => Pi.single a ((τ l : ℕ) : ℤ)) fun l hl => by simp [hτ l hl]) η hη] with R hR _ using hR
    · exact .of_forall fun R h => absurd h hτ
  filter_upwards [h1] with R hR using hR (t R) (ht R)

theorem pole_shift (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    {c : Fin n → Space} (hc : ∀ l l', l ≠ l' → c l a ≠ c l' a) (hq : ∀ l, c l a < q a) (s : Bool)
    (t : ℕ → Fin 2) : Tendsto (fun R => mean i j ν R (row K (spots c 0 R) ++
        [.pole s (corner R q + Pi.single a ((t R : ℕ) : ℤ))]) -
      mean i j ν R (row K (spots c 0 R) ++ [.pole s (corner R q)])) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have h1 : ∀ᶠ R in atTop, ∀ τ : Fin 2, dist (mean i j ν R (row K (spots c 0 R) ++
      [.pole s (corner R q + Pi.single a ((τ : ℕ) : ℤ))]) -
        mean i j ν R (row K (spots c 0 R) ++ [.pole s (corner R q)])) 0 < η :=
    eventually_all.mpr fun τ => Metric.tendsto_nhds.mp (pole_slide h hij hf hc hq s τ) η hη
  filter_upwards [h1] with R hR using hR (t R)

/-- A site and its mirror image. -/
def glass (a : Fin 3) (m : ℝ) (R : ℕ) (p : Space) : Site :=
  (Normal.axis a).mirror (pane m R) (corner R p)

theorem glass_poles (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hp : p a < m) (hq : q a < m) :
    Tendsto (fun R => mean i j ν R [.pole true (corner R p),.pole false (glass a m R q)] -
      read i j ν [.pole true p,.pole false (image a m q)] R) atTop (𝓝 0) := by
  choose t ht using fun R => mirror_site a m q R
  have h1 := pole_shift (K := ![(true,true)]) (c := ![p]) (q := image a m q) (a := a) h hij hf
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (by simp [image_self]; linarith) false t
  refine h1.congr fun R => ?_
  rw [glass,ht R]
  simp [row,mark,spots,read,Piece.atom]

theorem glass_left (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hxy : x a ≠ y a) (hx : x a < m) (hy : y a < m) (hq : q a < m) :
    Tendsto (fun R => mean i j ν R [.site true (corner R x),.site true (corner R y),
        .pole false (glass a m R q)] - 2 * coefficient i j ν R *
          (‖x - image a m q‖⁻¹ * ‖y - image a m q‖⁻¹)) atTop (𝓝 0) := by
  choose t ht using fun R => mirror_site a m q R
  have hi := image_self a m q
  have h1 := pole_shift (K := ![(false,true),(false,true)]) (c := ![x,y]) (q := image a m q) (a := a)
    h hij hf (by simpa [Fin.forall_fin_two] using ⟨hxy,hxy.symm⟩)
    (by simp only [Fin.forall_fin_two,Matrix.cons_val,hi]; constructor <;> linarith) false t
  have h2 := h1.add (leg_two (e := a) (a := x) (b := y) (x := image a m q) h hij hf hxy
    (by rw [hi]; intro; linarith) (by rw [hi]; intro; linarith))
  rw [add_zero] at h2
  refine h2.congr fun R => ?_
  rw [glass,ht R]
  simp [row,mark,spots,read,Piece.atom,List.ofFn_succ,Atom.site]

theorem glass_right (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hxy : x a ≠ y a) (hx : x a < m) (hy : y a < m) (hp : p a < m) :
    Tendsto (fun R => mean i j ν R [.pole true (corner R p),.site false (glass a m R x),
        .site false (glass a m R y)] - 2 * coefficient i j ν R *
          (‖image a m x - p‖⁻¹ * ‖image a m y - p‖⁻¹)) atTop (𝓝 0) := by
  choose t ht using fun R => mirror_site a m x R
  choose t' ht' using fun R => mirror_site a m y R
  have hi := image_self a m x
  have hi' := image_self a m y
  have h1 := row_shift (K := ![(true,true),(false,false),(false,false)])
    (c := ![p,image a m x,image a m y]) (a := a) h hij hf (by
      intro k l hkl
      fin_cases k <;> fin_cases l <;> try exact absurd rfl hkl
      all_goals
        simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val,hi,hi']
        intro h0
        exact hxy (by linarith)) (fun R => ![0,t R,t' R]) (by
      intro R l
      fin_cases l <;> simp)
  have h2 := h1.add (leg_two (e := a) (a := image a m x) (b := image a m y) (x := p) h hij hf
    (by rw [hi,hi']; intro; exact hxy (by linarith)) (by rw [hi]; intro; linarith)
      (by rw [hi']; intro; linarith))
  rw [add_zero] at h2
  refine h2.congr fun R => ?_
  have h3 : read i j ν [.spot true (image a m x),.spot true (image a m y),.pole false p] R =
      read i j ν [.pole true p,.spot false (image a m x),.spot false (image a m y)] R := by
    rw [← read_flip]
    exact read_perm ((List.perm_append_comm (l₁ := [Piece.pole true p])
      (l₂ := [.spot false (image a m x),.spot false (image a m y)])).symm)
  rw [h3,glass,ht R,glass,ht' R]
  simp [row,mark,spots,read,Piece.atom,List.ofFn_succ,Atom.site]

theorem glass_spots (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) {u v : Space}
    (huv : u a ≠ v a) (hu : u a < m) (hv : v a < m) (hxy : x a ≠ y a) (hx : x a < m) (hy : y a < m) :
    Tendsto (fun R => mean i j ν R [.site true (corner R u),.site true (corner R v),
        .site false (glass a m R x),.site false (glass a m R y)] -
          (‖u - image a m x‖⁻¹ * ‖v - image a m y‖⁻¹ + ‖u - image a m y‖⁻¹ * ‖v - image a m x‖⁻¹))
            atTop (𝓝 0) := by
  choose t ht using fun R => mirror_site a m x R
  choose t' ht' using fun R => mirror_site a m y R
  have hi := image_self a m x
  have hi' := image_self a m y
  have h1 := row_shift (K := ![(false,true),(false,true),(false,false),(false,false)])
    (c := ![u,v,image a m x,image a m y]) (a := a) h hij hf (by
      intro k l hkl
      fin_cases k <;> fin_cases l <;> try exact absurd rfl hkl
      all_goals
        simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val,hi,hi']
        first
        | exact huv
        | exact huv.symm
        | (intro h0; exact hxy (by linarith))) (fun R => ![0,0,t R,t' R]) (by
      intro R l
      fin_cases l <;> simp)
  have h2 := h1.add (spot_four (e := a) (a := u) (b := v) (x := image a m x) (y := image a m y) h hij hf
    huv (by rw [hi]; intro; linarith) (by rw [hi']; intro; linarith) (by rw [hi]; intro; linarith)
      (by rw [hi']; intro; linarith) (by rw [hi,hi']; intro; exact hxy (by linarith)))
  rw [add_zero] at h2
  refine h2.congr fun R => ?_
  rw [glass,ht R,glass,ht' R]
  simp [row,mark,spots,read,Piece.atom,List.ofFn_succ,Atom.site]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
