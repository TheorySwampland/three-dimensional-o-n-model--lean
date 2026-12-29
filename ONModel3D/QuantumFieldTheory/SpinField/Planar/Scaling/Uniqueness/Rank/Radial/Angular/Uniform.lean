module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Control

/-! Away from collisions, the unweighted row sums vary continuously.
This supplies a locally common budget for families of placements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

variable {X : Type*} {l : Filter X} {z : Config 2 n} {w : X → Config 2 n}

def amount (Δ : ℝ) (q : Fin n → Bool) (z : Config 2 n) :=
  1 + ∑ i, ∑ j, slot Δ q z (fun _ => 1) i j

theorem amount_one (Δ : ℝ) (q : Fin n → Bool) (z : Config 2 n) :
    1 ≤ amount Δ q z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => slot_nonneg (fun _ => zero_le_one) ..)

theorem ready_of_amount {P : Slice s} (hn : P.n ≤ 4)
    {C : ℝ} (h : amount Δ P.q P.z ≤ C) :
    Ready Δ C P (fun _ => 1) := by
  refine ⟨hn,fun _ => zero_lt_one,fun _ => le_rfl,fun i => ?_⟩
  refine le_trans ?_ h
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact Finset.single_le_sum
    (f := fun i => ∑ j, slot Δ P.q P.z (fun _ => 1) i j)
    (fun _ _ => Finset.sum_nonneg fun _ _ => slot_nonneg (fun _ => zero_le_one) ..)
    (Finset.mem_univ i)

theorem amount_limit (Δ : ℝ) (q : Fin n → Bool) (hz : Good z)
    (ht : Tendsto w l (𝓝 z)) :
    Tendsto (fun i => amount Δ q (w i)) l (𝓝 (amount Δ q z)) := by
  refine tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => ?_)
  by_cases he : q i = q j
  · simp only [slot,he,ite_true]
    exact tendsto_const_nhds
  have hn := sub_ne_zero.mpr (hz.1.ne fun h => he (congrArg q h))
  have hh := (tendsto_pi_nhds.mp ht i).sub (tendsto_pi_nhds.mp ht j)
  simp only [slot,ite_eq_right he,one_mul,edge]
  exact ((mass_limit ht hz Δ i).mul (mass_limit ht hz Δ j)).mul
    (((continuous_radius.tendsto _).comp hh).rpow_const (Or.inl (radius_pos hn).ne'))

theorem uniform (Δ : ℝ) (hn : n ≤ 4) (q : Fin n → Bool)
    (hw : ∀ x, Place s (w x)) (hz : Place s z) (ht : Tendsto w l (𝓝 z)) :
    ∃ C, 1 ≤ C ∧ ∀ᶠ i in l, Ready Δ C ((hw i).slice q) (fun _ => 1) := by
  refine ⟨amount Δ q z + 1,(amount_one Δ q z).trans (le_add_of_nonneg_right zero_le_one),?_⟩
  filter_upwards [(amount_limit Δ q hz.good ht).eventually_le_const (lt_add_one _)] with i hi
  exact ready_of_amount hn hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
