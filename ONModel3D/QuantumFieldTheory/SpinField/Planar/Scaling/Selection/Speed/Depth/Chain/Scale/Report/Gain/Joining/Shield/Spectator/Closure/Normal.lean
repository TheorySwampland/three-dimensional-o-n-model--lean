module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Relation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Information

/-! Use the exterior bound for the row space, then normality for the final scalar. Compact sine and cosine modes suffice for every bounded measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure

open Filter MeasureTheory Network Critical
open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (Window info record info_le)
open Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {O : Set (Point 2)} {I : Type} [MeasurableSpace I] {μ : FieldLaw 2}
    {Y Z Z' : Field 2 → ℝ} {L : N I} {v : I → Field 2 → ℝ} {B : ℝ}

open Letter.Period.Magnetic.Initial (wave wave_le)
open Recovery.Strong.Magnetic (evaluate)

namespace Integrals

variable (h : Integrals O μ v Y) (L : N I)

include h in
theorem stable : Stable (h.space L : Set (Field 2 → ℝ)) := by
  intro u f C hu hb ht
  have h₀ (n) : Observation O (u n) := (hu n).1
  have h₁ (n) : Evaluated μ L v Y (u n) := (hu n).2
  have h₂ := Observation.limit h₀ hb ht
  obtain ⟨K,hK,hk⟩ := h.uniform_bound C
  choose q hq he using h₁
  have hlim (i) : Tendsto (fun n => q n i) atTop (𝓝 (pairing μ (v i) f)) := by
    simp_rw [hq]
    exact pairing_limit (h.row i) h₀ hb ht
  have hm : Measurable (fun i => pairing μ (v i) f) :=
    measurable_of_tendsto_metrizable (fun n => Table.measurable (q n))
      (tendsto_pi_nhds.mpr hlim)
  have hnorm (n i) : ‖q n i‖ ≤ K := by
    rw [Real.norm_eq_abs,hq]
    exact hk _ (h₀ n) (hb n) i
  let a := Table.ofBound (fun i => pairing μ (v i) f) hm K
    (fun i => le_of_tendsto (hlim i).norm (.of_forall fun n => hnorm n i))
  refine ⟨h₂,a,fun _ => rfl,?_⟩
  have heval := N.bounded_convergence L (u := q) (f := a)
    (fun n => (Table.norm_le hK).mpr (hnorm n)) hlim
  simp_rw [he] at heval
  exact tendsto_nhds_unique heval (pairing_limit h.signal h₀ hb ht)

def tests (h : Integrals O μ v Y) (L : N I) : Tests (Field 2) where
  space := h.space L
  stable := h.stable L
  bounded _ hf := hf.1.bounded

include h in
theorem extend (hw : ∀ (f : Window O) (a : ℂ), ‖a‖ ≤ 1 → Evaluated μ L v Y (mode f a))
    (hz : Measurable[info O] Z) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ ω, |Z ω| ≤ C) : Evaluated μ L v Y Z := by
  have hm (f : Window O) (a : ℂ) : Observation O (mode f a) := by
    have ht : Continuous (wave a) := by unfold wave; fun_prop
    exact ⟨ht.measurable.comp (evaluate f.property.1 f.property.2),‖a‖,
      fun ω => wave_le a (ω f.val)⟩
  exact ((h.tests L).exterior (fun f a ha => ⟨hm f a,hw f a ha⟩) hz hc hb).2

end Integrals

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure
end
