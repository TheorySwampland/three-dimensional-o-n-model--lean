module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Stable

/-! Each fixed length of a marked chain is continuous in ordinary magnetic point readings. The intermediate matrices and the dilation factor move with the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Network.Flow
open Network.Flow.Cut (Label Combination label synth synth_apply gram scene)
open Insertion.Radial (flow flow_symm flow_vector vector_eq_state energy)
open scoped Topology Ring

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ} {P : I → FieldLaw 2}
    {v : ∀ i, Hall (k i) (δ i)} {v₀ : Hall K Δ} {B : ℝ}
    {κ : Type} [Fintype κ] {c d : κ → Combination}

theorem one_step (s : Data Q K Δ) (hB : 1 < B) (a : Label) (x : Hall K Δ) :
    ⟪point K Δ a,radial K Δ B x⟫ = energy Δ a.val.length B⁻¹ *
      ⟪point K Δ (label ((unit_inv hB).word a.val)),x⟫ := by
  rw [radial,← flow_symm s.conformal s.bounded (unit_inv hB),point,
    flow_vector s.conformal s.bounded (unit_inv hB),point,vector_eq_state]
  exact real_inner_smul_left _ _ _

theorem Along.step (h : Along l v v₀) (s : Data Q K Δ)
    (hi : ∀ᶠ i in l, Data (P i) (k i) (δ i)) (hd : Tendsto δ l (𝓝 Δ)) (hB : 1 < B) :
    Along l (fun i => radial (k i) (δ i) B (v i)) (radial K Δ B v₀) := by
  intro a
  have he : Tendsto (fun i => energy (δ i) a.val.length B⁻¹) l
      (𝓝 (energy Δ a.val.length B⁻¹)) := by
    unfold energy
    exact (tendsto_const_nhds.rpow hd (Or.inl (unit_inv hB).1.ne')).pow _
  rw [one_step s hB]
  exact (he.mul (h (label ((unit_inv hB).word a.val)))).congr'
    (hi.mono fun _ hi' => (one_step hi' hB a _).symm)

variable (hu : ∀ q, Along l (fun i => labels (k i) (δ i) q) (labels K Δ q))

omit [Fintype κ] in
theorem Along.probed (h : Along l v v₀) (d : κ → Combination) :
    Tendsto (fun i => Cut.probe (labels (k i) (δ i) ∘ d) (v i)) l
      (𝓝 (Cut.probe (labels K Δ ∘ d) v₀)) :=
  tendsto_pi_nhds.mpr fun j => h.test (d j)

include hu

theorem along_columns {z : I → κ → ℝ} {z₀ : κ → ℝ} (hz : Tendsto z l (𝓝 z₀))
    (c : κ → Combination) :
    Along l (fun i => synth (labels (k i) (δ i) ∘ c) (z i)) (synth (labels K Δ ∘ c) z₀) := by
  intro a
  simp only [synth_apply,inner_sum,real_inner_smul_right,Function.comp_apply]
  exact tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp hz j).mul (hu (c j) a)

theorem inverse_limit (hcd : IsUnit (gram (labels K Δ) c d)) :
    Tendsto (fun i => (gram (labels (k i) (δ i)) c d)⁻¹ʳ) l
      (𝓝 (gram (labels K Δ) c d)⁻¹ʳ) := by
  obtain ⟨a,ha⟩ := hcd
  have hc : ContinuousAt Ring.inverse (gram (labels K Δ) c d) :=
    ha ▸ NormedRing.inverse_continuousAt a
  apply hc.tendsto.comp
  apply Cut.tendsto_matrix
  intro a b
  simp only [gram,Cut.pair_entry,Function.comp_apply]
  exact (hu (c b)).test (d a)

theorem Along.projected (h : Along l v v₀) (hcd : IsUnit (gram (labels K Δ) c d)) :
    Along l
      (fun i => synth (labels (k i) (δ i) ∘ c) ((gram (labels (k i) (δ i)) c d)⁻¹ʳ
        (Cut.probe (labels (k i) (δ i) ∘ d) (v i))))
      (synth (labels K Δ ∘ c) ((gram (labels K Δ) c d)⁻¹ʳ (Cut.probe (labels K Δ ∘ d) v₀))) := by
  have hc : Continuous (fun p : ((κ → ℝ) →L[ℝ] κ → ℝ) × (κ → ℝ) => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact along_columns hu ((hc.tendsto _).comp ((inverse_limit hu hcd).prodMk_nhds
    (h.probed d))) c

theorem marked_limit (s : Data Q K Δ) (hi : ∀ᶠ i in l, Data (P i) (k i) (δ i))
    (hd : Tendsto δ l (𝓝 Δ)) (hB : 1 < B) (hcd : IsUnit (gram (labels K Δ) c d))
    (q : Combination) (n : ℕ) :
    Along l (fun i => (scene (radial (k i) (δ i) B) (labels (k i) (δ i)) c d).chain n
      (labels (k i) (δ i) q))
      ((scene (radial K Δ B) (labels K Δ) c d).chain n (labels K Δ q)) := by
  induction n with
  | zero =>
    simp only [Cut.Mark.chain_zero]
    exact (hu q).step s hi hd hB
  | succ n ih =>
    have he := (ih.sub (ih.projected hu hcd)).step s hi hd hB
    simp only [Cut.Mark.chain,pow_succ',mul_assoc]
    exact he

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
