module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Root.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Report
import Mathlib.Tactic.Ring

/-! Replace only the origin row by one deterministic
probability table. The resulting signed correction is pointwise
centered and its variation costs twice the field discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Reference MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Smooth.Exterior (core information information_mono)
open Recovery.Strong.Magnetic (info info_le le_exterior)
open Critical.Interaction (radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {W : Reader A} {a δ u : ℝ}
    {x : Point 2} {H Y : Field 2 → ℝ}

namespace Root

def rest (W : Reader A) (S : Finset Site) (hs : 0 ∈ S) (w : ↥S → A) (ω : Field 2) :=
  ∏ i ∈ Finset.univ.erase (⟨0,hs⟩ : ↥S), (W.sensor.read ω i.val).mass (w i)

theorem full (W : Reader A) (S : Finset Site) (hs : 0 ∈ S) (w : ↥S → A) (ω : Field 2) :
    probability W S w ω = (W.law ω).mass (w ⟨0,hs⟩) * rest W S hs w ω := by
  rw [probability,← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0,hs⟩ : ↥S)),origin]
  rfl

theorem exterior (hw : Inside W a) (S : Finset Site) (w : ↥S → A) (s : Finset ↥S)
    (hs : ∀ i ∈ s, a + δ ≤ ‖embed i.val - x‖) :
    Measurable[info (beyond x δ)] (fun ω => ∏ i ∈ s, (W.sensor.read ω i.val).mass (w i)) ∧
      ∀ ω, |∏ i ∈ s, (W.sensor.read ω i.val).mass (w i)| ≤ 1 := by
  refine ⟨Finset.measurable_prod s fun i hi => reader_beyond hw i.val (hs i hi) (w i),?_⟩
  intro ω
  rw [abs_of_nonneg (Finset.prod_nonneg fun (i : ↥S) _ =>
    ((W.sensor.read ω i.val).positive (w i)).le)]
  exact Finset.prod_le_one₀ (fun i _ => ((W.sensor.read ω i.val).positive (w i)).le)
    fun i _ => (W.sensor.read ω i.val).le_one (w i)

theorem integrable (μ : FieldLaw 2) (W : Reader A) (hH : Measurable H)
    (hB : ∃ C, ∀ ω, |H ω| ≤ C) (S : Finset Site) (w : ↥S → A) (s : Finset ↥S) :
    Integrable (fun ω => H ω * ∏ i ∈ s, (W.sensor.read ω i.val).mass (w i)) μ.toMeasure := by
  obtain ⟨C,hC⟩ := hB
  have hZ : Measurable (fun ω => ∏ i ∈ s, (W.sensor.read ω i.val).mass (w i)) :=
    Finset.measurable_prod s fun i _ => W.sensor.measurable i.val (w i)
  refine (integrable_const C).mono' (hH.mul hZ).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Finset.prod_nonneg fun (i : ↥S) _ =>
    ((W.sensor.read ω i.val).positive (w i)).le)]
  exact (mul_le_of_le_one_right (abs_nonneg (H ω)) (Finset.prod_le_one₀
    (fun (i : ↥S) _ => ((W.sensor.read ω i.val).positive (w i)).le)
    fun (i : ↥S) _ => (W.sensor.read ω i.val).le_one (w i))).trans (hC ω)

def correction (W : Reader A) (H Y : Field 2 → ℝ) (ω : Field 2) (b : A) :=
  (H ω - Y ω) * ((W.law ω).mass b - (W.law 0).mass b)

theorem centered (W : Reader A) (H Y : Field 2 → ℝ) (ω : Field 2) :
    ∑ b, correction W H Y ω b = 0 := by
  unfold correction
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,(W.law ω).total,(W.law 0).total,sub_self,mul_zero]

theorem cost (W : Reader A) (H Y : Field 2 → ℝ) (ω : Field 2) :
    Variation (correction W H Y) ω ≤ 2 * |H ω - Y ω| := by
  simp only [Variation,correction,abs_mul,← Finset.mul_sum]
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (discrepancy (W.law ω) (W.law 0)) (abs_nonneg _)

theorem replace (W : Reader A) (hH : Measurable H) (hY : Measurable Y)
    (hB : ∃ C, ∀ ω, |H ω| ≤ C) (hC : ∃ C, ∀ ω, |Y ω| ≤ C)
    (S : Finset Site) (hs : 0 ∈ S) (w : ↥S → A)
    (hp : (∫ ω, Y ω * rest W S hs w ω ∂μ.toMeasure) =
      ∫ ω, H ω * rest W S hs w ω ∂μ.toMeasure) :
    (∫ ω, H ω * probability W S w ω ∂μ.toMeasure) =
      ∫ ω, Y ω * probability W S w ω + inserted W (correction W H Y) S hs w ω ∂μ.toMeasure := by
  let Z := rest W S hs w
  let v := (W.law 0).mass (w ⟨0,hs⟩)
  have ht : Integrable (fun ω => H ω * probability W S w ω) μ.toMeasure :=
    integrable μ W hH hB S w Finset.univ
  have h₁ : Integrable (fun ω => Y ω * Z ω) μ.toMeasure :=
    integrable μ W hY hC S w (Finset.univ.erase ⟨0,hs⟩)
  have h₂ : Integrable (fun ω => H ω * Z ω) μ.toMeasure :=
    integrable μ W hH hB S w (Finset.univ.erase ⟨0,hs⟩)
  have he (ω) : Y ω * probability W S w ω + inserted W (correction W H Y) S hs w ω =
      H ω * probability W S w ω + v * (Y ω * Z ω - H ω * Z ω) := by
    rw [full W S hs]
    change Y ω * ((W.law ω).mass (w ⟨0,hs⟩) * Z ω) +
      (H ω - Y ω) * ((W.law ω).mass (w ⟨0,hs⟩) - v) * Z ω = _
    unfold Z
    ring
  simp_rw [he]
  have h₃ : Integrable (fun ω => Y ω * Z ω - H ω * Z ω) μ.toMeasure := h₁.sub h₂
  rw [integral_add ht (h₃.const_mul v),integral_const_mul,integral_sub h₁ h₂]
  change (∫ ω, Y ω * Z ω ∂μ.toMeasure) = ∫ ω, H ω * Z ω ∂μ.toMeasure at hp
  rw [hp,sub_self,mul_zero,add_zero]

end Root

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
