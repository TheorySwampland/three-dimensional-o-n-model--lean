module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Higher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Product

/-! Recover the even magnetic moments of variable-temperature limits
from arbitrarily large orders. A fixed pair in the physical unit
contributes exactly one half to either side of the clustering identity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse

open Critical Critical.Interaction Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Equator.Rigid.Sparse (Agree product_eq)
open FirstZero.Ball (Analytic)

variable {S : LatticeFamily} {P Q : FieldLaw 2} {η c C : ℝ} {n m : ℕ}

theorem reconstructs (hS : IsRawField S) (hP : P ∈ family S) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
      Reconstructs P M W ∧ RepresentsSeparated M (Equator.Magnetic.kernel P) ∧
      Analytic (Equator.Magnetic.kernel P) := by
  obtain ⟨M,W,hr⟩ := family_reconstructs hS hP
  obtain ⟨K,hk,ha⟩ := FirstZero.Ball.exists_analytic hr
  exact ⟨M,W,hr,Equator.Magnetic.represents hr.1 hk,Equator.Magnetic.analytic hr.1 hk ha⟩

variable (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hP : P ∈ family S) (hQ : Q ∈ family S)

include hS hg hη hc hP

theorem half : Equator.Magnetic.kernel P 2 ![0,0] ![Pi.single 0 1,0] = 1 / 2 := by
  have hi : (Pi.single 0 1 : Point 2) ≠ 0 := fun e => by simpa using congrFun e 0
  have hr : Interaction.radius (Pi.single 0 1 : Point 2) = 1 := by simp [Interaction.radius,Pi.single_apply]
  erw [Axis.pair hS hP 0 0 hi,ite_eq_left rfl,sub_zero,hr]
  obtain ⟨_,_,_,h⟩ := hP
  rw [h.profile_one hS hg hη hc]

include hQ

theorem down (h : Agree (Equator.Magnetic.kernel P) (Equator.Magnetic.kernel Q) (n+2)) :
    Agree (Equator.Magnetic.kernel P) (Equator.Magnetic.kernel Q) n := by
  intro l x hx
  have hy : Function.Injective (![Pi.single 0 1,0] : Config 2 2) := by
    apply Matrix.injective_pair_iff_ne.mpr
    intro e
    simpa using congrFun e 0
  obtain ⟨_,_,hr,hk,_⟩ := reconstructs hS hP
  obtain ⟨_,_,ht,hl,_⟩ := reconstructs hS hQ
  have he := product_eq hr hk ht hl h l ![0,0] hx hy
  erw [half hS hg hη hc hP,half hS hg hη hc hQ] at he
  exact mul_right_cancel₀ (by norm_num : (1:ℝ) / 2 ≠ 0) he

theorem descend (hn : n ≤ m) (h : Agree (Equator.Magnetic.kernel P) (Equator.Magnetic.kernel Q) (m+m)) :
    Agree (Equator.Magnetic.kernel P) (Equator.Magnetic.kernel Q) (n+n) := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [show m.succ+m.succ = m+m+2 by omega] at h
    exact ih (down hS hg hη hc hP hQ h)

theorem same (h : ∃ᶠ m in atTop, Agree (Equator.Magnetic.kernel P) (Equator.Magnetic.kernel Q) (m+m)) :
    Integral.Same P Q := by
  rintro _ _ ⟨n,rfl⟩
  obtain ⟨_,he,hn⟩ := (h.and_eventually (eventually_ge_atTop n)).exists
  exact descend hS hg hη hc hP hQ hn he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse
