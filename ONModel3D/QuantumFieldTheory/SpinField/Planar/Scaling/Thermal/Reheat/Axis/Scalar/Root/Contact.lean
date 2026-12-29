module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Regular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! At a fixed positive contact distance, zooming the mesh preserves
the original spin configuration. The factor in each two-point reading
cancels the change of magnetic unit for that same row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius project ScalarTest)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Contact (patch weight_zoom transport)
open NonGaussian.Harmonic.Pair (axis_ne)
open Stress.Fixed.Gap.Visitor (unitShell)

variable {b : ℕ → Length.Band} {a z : ℕ → Spacing} {X : ℕ → Table}
    {F U : Entries} {D s t : ℝ} {Q : FieldLaw 2} {u : Point 2}

private theorem zoom_pair (ha : Vanishing a) (hs : 0 < s) (hp : 0 < profile Q s)
    (h : Samples b (zoomMesh s hs ∘ a) (fun k => zoomUnit (z k) hp) X U D)
    (hu : u ∈ unitShell) (ht : 2*s < t) (i j : Fin 3)
    (hf : Sphere.Follows Q (fun n l y x => F n l y i j x)
      (fun n l y x => U n l y i j x) s) :
    Tendsto (fun k => Contact.weight (b k) (a k) (z k)
      (transport (Collision.cell (zoomMesh s hs (a k)) u) (X k i j)) t)
      atTop (𝓝 (blowUp (pairTensor F t) 0 s i j u)) := by
  have ht' : 2 < t/s := (lt_div_iff₀ hs).mpr ht
  have ht₀ := zero_lt_two.trans ht'
  have hsep := shell_separated ht₀ (p := 0) (Or.inl rfl) one_pos
    (by simpa only [mul_one] using ht') hu
  simp only [one_smul,zero_add] at hsep
  have hi : Function.Injective (Fin.cons u (![0,axisPoint (t/s)] : Config 2 2)) := by
    refine Fin.cons_injective_iff.mpr ⟨?_,Matrix.injective_pair_iff_ne.mpr (axis_ne ht₀).symm⟩
    rintro ⟨p,he⟩
    fin_cases p
    · exact hsep.1 (by simpa using he.symm)
    · exact hsep.2 (by simpa using he.symm)
  have he : s • (![0,axisPoint (t/s)] : Config 2 2) = ![0,axisPoint t] := by
    funext p
    fin_cases p <;> simp [Contact.axisPoint_smul,mul_div_cancel₀ _ hs.ne']
  let w := ((Real.sqrt (profile Q s))⁻¹)^2
  have hw : w ≠ 0 := pow_ne_zero _ (inv_ne_zero (Real.sqrt_pos.mpr hp).ne')
  have hv : pairTensor U (t/s) i j u = w * blowUp (pairTensor F t) 0 s i j u := by
    have hc := hf (n := 2) (fun _ => 0) _ _ hi
    dsimp only at hc
    rw [pairTensor,hc,he,blowUp,zero_add,pairTensor]
    dsimp only [w]
    ring
  have hlim := (h.pair (zoomMesh_vanishing ha hs) ht₀ hsep.1 hsep.2 i j).const_mul w⁻¹
  rw [hv,inv_mul_cancel_left₀ hw] at hlim
  refine hlim.congr fun k => ?_
  simp only [Function.comp_apply,weight_zoom hs hp]
  exact inv_mul_cancel_left₀ hw _

theorem observed (ha : Vanishing a) (hD : 0 ≤ D) (r : ℝ) (hr : 0 < r)
    (hw : ∀ s > (0:ℝ), 0 < profile Q s)
    (h : ∀ s : ℝ, ∀ hs : 0 < s, ∃ (Y : ℕ → Table) (U : Entries),
      Samples b (zoomMesh s hs ∘ a) (fun k => zoomUnit (z k) (hw s hs)) Y U D ∧
        ∀ i j, Sphere.Follows Q (fun n l y x => F n l y i j x)
          (fun n l y x => U n l y i j x) s) :
    Contact.Observed b a z F r := by
  intro δ hδ
  refine ⟨D,hD,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos (lt_min hr one_pos))] with s hs u hu i j
  have hs' : 2*s < r := by linarith only [hs.2,min_le_left r 1]
  have hs'' : 2*s < 1 := by linarith only [hs.2,min_le_right r 1]
  obtain ⟨Y,U,hm,hf⟩ := h s hs.1
  have ht := zoom_pair ha hs.1 (hw s hs.1) hm hu hs' i j (hf i j)
  have h₁ := zoom_pair ha hs.1 (hw s hs.1) hm hu hs'' i j (hf i j)
  apply Eventually.frequently
  filter_upwards [hm.tests,hm.prediction,Metric.tendsto_nhds.mp ht δ hδ,
      Metric.tendsto_nhds.mp h₁ δ hδ] with k hk hq hv hv'
  dsimp only
  rw [← Contact.patch_zoom hs.1,patch,one_smul]
  let o := Collision.cell (zoomMesh s hs.1 (a k)) u
  refine ⟨transport o (Y k i j),(hk i j).transport o,?_,?_,?_⟩
  · rw [Contact.project_transport_sq (b k) o (hk i j).continuous]
    exact hq i j
  · rw [dist_comm,Real.dist_eq] at hv
    exact hv.le
  · rw [dist_comm,Real.dist_eq] at hv'
    exact hv'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root
end
