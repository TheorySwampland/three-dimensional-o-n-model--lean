module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Side
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Atom.Unique
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Atom.Exist
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sign

/-! Indecomposable parts of the space under the radial contraction. Each part is cut out
by a multiplier and has one nonnegative vector of lowest energy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Planar.Recovery.Plane.Arm.Collar (positive)
open Planar.Recovery.Plane.Arm.Product (cut)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An indecomposable part e with its lowest energy d and its nonnegative ground vector v. -/
structure Bottom (D : VonNeumannAlgebra H) (P : Set H) (K : H →L[ℂ] H) (v : H) (d : ℝ) (e : H →L[ℂ] H) : Prop where
  mem : e ∈ D
  idem : e * e = e
  adjoint : e.adjoint = e
  commute : Commute e K
  pos : v ∈ P
  unit : ‖v‖ = 1
  eigen : K v = ((Real.exp (-d) : ℝ) : ℂ) • v
  own : e v = v
  bound : ∀ x, ‖K (e x)‖ ≤ Real.exp (-d) * ‖e x‖
  strict : ∀ x ∈ P, e x ≠ 0 → 0 < (⟪e x, v⟫_ℂ).re
  atom : ∀ q ∈ D, q * q = q → q.adjoint = q → Commute q K → q v = v ∨ q v = 0

variable {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {X Y : Set ℂ}

/-- A projection among the multipliers is the restriction to a set. -/
theorem Board.projection (B : Board M D P X Y) (hD : D ≤ D.commutant) {q : H →L[ℂ] H} (hq : q ∈ D)
    (h₁ : q * q = q) (h₂ : q.adjoint = q) : ∃ s hs, B.flat q = cut B.T.law s hs := by
  let u : H →L[ℂ] H := q + q - 1
  have hu : u ∈ D := sub_mem (add_mem hq hq) (one_mem D)
  have hu₁ : u * u = 1 := by
    change (q + q - 1) * (q + q - 1) = 1
    simp only [sub_mul, mul_sub, add_mul, mul_add, h₁, one_mul, mul_one]
    abel
  have hu₂ : u.adjoint = u := by
    rw [map_sub, map_add, h₂]
    congr 1
    exact star_one _
  obtain ⟨s, hs, he⟩ := sign_of_commute (u := B.flat u) (by rw [← B.flat_mul, hu₁, B.flat_one])
    (by rw [B.flat_adjoint, hu₂]) (B.flat_cut hD hu)
  refine ⟨s, hs, ContinuousLinearMap.ext fun x => ?_⟩
  have h₃ : B.flat u = B.flat q + B.flat q - 1 := by
    change B.E.conjStarAlgEquiv.symm (q + q - 1) = _
    rw [map_sub, map_add, map_one]
    rfl
  have h₄ : cut B.T.law s hs + cut B.T.law sᶜ hs.compl = 1 := (cut_split (μ := B.T.law) s hs).2.2.2
  have h₅ : B.flat q x + B.flat q x - x = cut B.T.law s hs x - cut B.T.law sᶜ hs.compl x :=
    DFunLike.congr_fun (h₃.symm.trans he) x
  have h₆ : cut B.T.law s hs x + cut B.T.law sᶜ hs.compl x = x := DFunLike.congr_fun h₄ x
  have h₇ : (2 : ℂ) • B.flat q x = (2 : ℂ) • cut B.T.law s hs x := by
    rw [two_smul, two_smul]
    calc
      _ = (B.flat q x + B.flat q x - x) + x := by abel
      _ = (cut B.T.law s hs x - cut B.T.law sᶜ hs.compl x) +
          (cut B.T.law s hs x + cut B.T.law sᶜ hs.compl x) := by rw [h₅, h₆]
      _ = _ := by abel
  exact smul_right_injective _ (two_ne_zero' ℂ) h₇

variable {K : H →L[ℂ] H}

/-- Two parts that meet have the same ground vector. -/
theorem Bottom.unique (B : Board M D P X Y) (hD : D ≤ D.commutant) (hk : ∀ x ∈ P, K x ∈ P) (hs : K.adjoint = K)
    {v v' : H} {d d' : ℝ} {e e' : H →L[ℂ] H} (h : Bottom D P K v d e) (h' : Bottom D P K v' d' e') (hne : e' v ≠ 0) :
    v = v' := by
  have hev : e' v = v := (h.atom e' h'.mem h'.idem h'.adjoint h'.commute).resolve_right hne
  have hp : 0 < (⟪v, v'⟫_ℂ).re := by
    have h₁ := h'.strict v h.pos hne
    rwa [hev] at h₁
  have hc : Real.exp (-d) = Real.exp (-d') := by
    have h₁ := K.adjoint_inner_left v' v
    rw [hs, h.eigen, h'.eigen, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h₁
    have h₂ : ⟪v, v'⟫_ℂ ≠ 0 := fun h₀ => by rw [h₀] at hp; exact lt_irrefl _ hp
    exact Complex.ofReal_injective (mul_right_cancel₀ h₂ h₁)
  obtain ⟨f, rfl⟩ := B.E.surjective v
  obtain ⟨g, rfl⟩ := B.E.surjective v'
  obtain ⟨t, ht, he⟩ := B.projection hD h'.mem h'.idem h'.adjoint
  have inj {A : H →L[ℂ] H} {f g : Lp ℂ 2 B.T.law} (h : A (B.E f) = B.E g) : B.flat A f = g :=
    B.E.injective (by rw [B.flat_apply, h])
  have hatom {v : H} {d : ℝ} {e : H →L[ℂ] H} (h : Bottom D P K v d e) (f : Lp ℂ 2 B.T.law) (hf : B.E f = v)
      (s hs) (hc : Commute (cut B.T.law s hs) (B.flat K)) : cut B.T.law s hs f = f ∨ cut B.T.law s hs f = 0 := by
    let q := B.E.conjStarAlgEquiv (cut B.T.law s hs)
    have hq : B.flat q = cut B.T.law s hs := B.flat_back _
    have h₁ := h.atom q (B.cuts s hs) (by
      rw [← map_mul, (cut_split (μ := B.T.law) s hs).1]) (by
      refine B.E.conjStarAlgEquiv.symm.injective ?_
      change B.flat q.adjoint = B.flat q
      rw [← B.flat_adjoint, hq, Planar.Recovery.Plane.Arm.Product.cut_adjoint])
      (B.flat_commute.mp (by rw [hq]; exact hc))
    rw [← hf, ← B.flat_apply, hq] at h₁
    exact h₁.imp (fun h => B.E.injective h) fun h => B.E.injective (h.trans (map_zero _).symm)
  refine congrArg B.E (top_unique (K := B.flat K) (B.flat_keeps.mpr hk) (by rw [B.flat_adjoint, hs])
    (c := Real.exp (-d')) (Real.exp_pos _).le ((B.cone f).mp h.pos) ((B.cone g).mp h'.pos) ?_ ?_ ?_ (t := t) (ht := ht)
    ?_ ?_ ?_ (fun s hs hc => hatom h f rfl s hs hc) (fun s hs hc => hatom h' g rfl s hs hc) ?_)
  · rw [← B.E.norm_map f, ← B.E.norm_map g, h.unit, h'.unit]
  · exact inj (by rw [h.eigen, map_smul, hc])
  · exact inj (by rw [h'.eigen, map_smul])
  · rw [← he]
    exact inj hev
  · rw [← he]
    exact inj h'.own
  · intro x
    have h₁ := h'.bound (B.E x)
    rwa [← B.flat_apply, ← B.flat_apply, B.E.norm_map, B.E.norm_map, he] at h₁
  · rwa [B.E.inner_map_map] at hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
