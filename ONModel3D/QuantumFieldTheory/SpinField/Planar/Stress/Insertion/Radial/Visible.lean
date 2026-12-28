module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Riesz

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Recover the unique compatible low-energy representative of a local
observable from its exterior magnetic evaluations on small spheres. -/

variable {G F : ScalarStressKernel 2 (Fin 2)} {Δ p t ρ C : ℝ} {c : Fixed.Part}

theorem scaled_outer (ht : UnitRadius t) (ρ : ℝ) (x : Word) :
    (t*ρ) • (ht.word x).outer = ρ • x.outer := by
  funext i
  change (t*ρ) • inversion (t • x.point i) = ρ • inversion (x.point i)
  rw [inv_scale ht.1,smul_smul,mul_comm t,mul_inv_cancel_right₀ ht.1.ne']

theorem radial_flow (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hρ : 0 < ρ) (x : Word) :
    flow G Δ t (radialVector G Δ ρ x) = radialVector G Δ (t*ρ) (ht.word x) := by
  have hsize : (ht.word x).scale Δ = energy Δ x.length t ^ 2 * x.scale Δ :=
    size_scale Δ ht.1 x.point
  have hp : t ^ (-(x.length:ℝ)*Δ) = (energy Δ x.length t)⁻¹ := by
    rw [energy_eq Δ _ ht.1, neg_mul, Real.rpow_neg ht.1.le]
  have he : orbit G Δ t x = energy Δ x.length t • vector G Δ (ht.word x) := by
    rw [vector_eq_state]
    rfl
  rw [radialVector,radialVector,map_smul,flow_vector hc hb ht,he,smul_smul,hsize]
  congr 1
  rw [show (ht.word x).length = x.length from rfl,Real.mul_rpow ht.1.le hρ.le,hp]
  have hn := (energy_pos Δ x.length ht.1).ne'
  field_simp

theorem Represents.shrink {v : Space G Δ} (hr : Represents G F Δ c (t*ρ) v)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hρ : 0 < ρ) : Represents G F Δ c ρ (flow G Δ t v) := by
  intro x
  rw [flow_symm hc hb ht,radial_flow hc hb ht hρ,hr,scaled_outer]
  rfl

def Visible (G F : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ) (c : Fixed.Part)
    (v : Space G Δ) : Prop :=
  ∃ u : ℝ → Space G Δ, Backward G Δ p u ∧ u 1 = v ∧
    ∀ t : ℝ, UnitRadius t → Represents G F Δ c t (u t)

theorem Visible.mem {v : Space G Δ} (h : Visible G F Δ p c v) : v ∈ Band G Δ p := by
  obtain ⟨u,hu,he,_⟩ := h
  exact ⟨u,hu,he⟩

theorem Visible.unit {v : Space G Δ} (h : Visible G F Δ p c v) :
    Represents G F Δ c 1 v := by
  obtain ⟨u,_,rfl,he⟩ := h
  exact he _ unit_one

theorem SphereBound.visible (h : SphereBound G F Δ p c)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) :
    ∃! v, Visible G F Δ p c v := by
  obtain ⟨C,R,hC,hR,hB⟩ := h
  let r := min 1 (R/2)
  have hr : UnitRadius r := ⟨lt_min one_pos (half_pos hR),min_le_left _ _⟩
  have hr' : r < R := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR)

  have hex (s : ℝ) (hs : UnitRadius s) : ∃ v : Space G Δ,
      Represents G F Δ c s v ∧ ‖v‖ ≤ C * r^(-p) * s^(-p) := by
    have ht := hr.mul hs
    have ht' : r*s < R := lt_of_le_of_lt (mul_le_of_le_one_right hr.1.le hs.2) hr'
    have hp := mul_nonneg hC.le (Real.rpow_nonneg ht.1.le (-p))
    obtain ⟨v,hv,he⟩ := riesz_word hp (read_bound ht.1 (hB _ ht.1 ht'))
    have hrep : Represents G F Δ c (r*s) v := (represents_iff ht.1 v).mpr he
    refine ⟨flow G Δ r v,hrep.shrink hc hb hr hs.1,(flow_contract hc hb hr v).trans ?_⟩
    rw [Real.mul_rpow hr.1.le hs.1.le,← mul_assoc] at hv
    exact hv
  choose! u hu hi using hex
  have hk : Backward G Δ p u := by
    refine ⟨?_,C*r^(-p),hi⟩
    intro a b ha hb'
    exact ((hu _ (ha.mul hb')).shrink hc hb ha hb'.1).unique (hu b hb') hb'.1
  exact ⟨u 1, ⟨u,hk,rfl,hu⟩,
    fun _ hv => hv.unit.unique (hu 1 unit_one) one_pos⟩

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
