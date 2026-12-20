module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection

/-! The equatorial case of the pair bound. A strict violation at the
middle latitude persists in a common thin slab of positive radial mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram Multi Multi.EasyPlane
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {T : Type} [Fintype T] [AddCommGroup T] {β : ℝ}

theorem equator_complexSpin (z : Circle) : complexSpin (middle,z) = z.val := by
  have he : 1 - middle.val = middle.val := by norm_num [middle]
  have hs : (Real.sqrt middle.val : ℂ) * (Real.sqrt middle.val : ℂ) = 1/2 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt middle.property.1]
    simp [middle]
  simp only [complexSpin,he]
  rw [mul_right_comm _ z.val,hs]
  ring

omit [Fintype T] in
def equatorGraph (hβ : 0 ≤ β) (π : Site →+ T) : EasyPlane T (T × Fin 3) where
  left := Prod.fst
  right e := e.1 + π (Pi.single e.2 1)
  planar _ := β
  axial _ := 0
  field _ := 0
  easy _ := by simpa using hβ

variable [Subsingleton (Transverse i j)]

omit [Fintype T] [AddCommGroup T] in
theorem equator_radius (u : Disc i j) : discRadius u = 1 := by
  simp [discRadius,Subsingleton.elim u.val 0]

omit [AddCommGroup T] in
theorem equator_source (h : i ≠ j) (p : T → ℝ) (u : T → Disc i j) (z : T → Circle) :
    source i j p (joined T h (u,z)) = planeSource p (fun v => (middle,z v)) := by
  simp only [source,joined,coord_joinSpin,equator_radius,Complex.ofReal_one,one_mul,
    planeSource,equator_complexSpin]

theorem equator_weight (h : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (u : T → Disc i j) (z : T → Circle) :
    torusWeight β π (joined T h (u,z)) = (equatorGraph hβ π).weight (fun v => (middle,z v)) := by
  have hz (v : T) : (u v).val = 0 := Subsingleton.elim _ _
  simp only [torusWeight,torusEnergy,joined,inner_joinSpin,equator_radius,hz,inner_zero_left,
    zero_add,one_mul,Finset.mul_sum,EasyPlane.weight,EasyPlane.energy,equatorGraph,Fintype.sum_prod_type,
    bondEnergy,zero_mul,add_zero,equator_complexSpin,Finset.sum_const_zero]

theorem torus_pair_bound_subsingleton (h : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T) :
    HasPairBound (torusLaw N β π) i j := by
  apply torus_pair_bound_of_gap
  intro p q hp hq d h₁ h₂
  have hc := continuous_expGap (continuous_source i j p) (continuous_source i j q) d
  have hd := continuous_pairGap (continuous_source i j p) (continuous_source i j q) d
  rw [integral_joined T h (F := fun η => expGap (source i j p) (source i j q) d η * torusWeight β π η)
    (hc.mul (continuous_torusWeight N β π))] at h₁
  rw [integral_joined T h (F := fun η => pairGap (source i j p) (source i j q) d η * torusWeight β π η)
    (hd.mul (continuous_torusWeight N β π))] at h₂
  simp only [expGap,pairGap,equator_source,equator_weight h hβ,integral_const,probReal_univ,
    one_smul] at h₁ h₂
  have hf := continuous_expGap (continuous_planeSource p) (continuous_planeSource q) d
  have hg := continuous_pairGap (continuous_planeSource p) (continuous_planeSource q) d
  have hw := (equatorGraph hβ π).continuous_weight
  obtain ⟨w,hw₁,hw₂⟩ := strict_slab (hf.mul hw) (hg.mul hw) h₁ h₂
  exact (equatorGraph hβ π).no_gap w hp hq d hw₁ hw₂

omit [Subsingleton (Transverse i j)] in
theorem torus_pair_bound_two (h : i ≠ j) (hn : (N : ℕ) = 2)
    (hβ : 0 ≤ β) (π : Site →+ T) : HasPairBound (torusLaw N β π) i j := by
  let : IsEmpty (Residual i j) := ⟨fun k => by
    have hi := k.property.1
    have hj := k.property.2
    omega⟩
  let : Subsingleton (Transverse i j) :=
    ⟨fun x y => by ext k; exact isEmptyElim k⟩
  exact torus_pair_bound_subsingleton h hβ π

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
