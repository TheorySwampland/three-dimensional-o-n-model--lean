module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Polynomial

/-! The coefficient at every arity is a single signed graph
measure. Only the chosen magnetic color survives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Slot (Local Mass point)
open QFTInfra.Foundation (Point)
open Packing (Points cube)
open Finset
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest IsUnitBumpAt)
open MeasureTheory Filter
open scoped Topology Classical

namespace Column
variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}


namespace Kit

variable (t : Kit F u Δ η)

def power (i : Fin 2) (k : ℕ) :=
  let p : Initial.Polynomial t.q :=
    ⟨k,fun _ => i,channels (t.leg i),fun j =>
      (Critical.tsupport_projectTest_subset (N := 2) j _).trans (t.support i)⟩
  p.mass t.layout t.admissible

theorem moment_power (i : Fin 2) (k : ℕ) (L : Table.Map (Local F u)) :
    t.momentAt i Δ L k = N.eval _ (t.power i k) L := by
  unfold momentAt power
  rw [Finset.sum_eq_single (fun _ => i)]
  · rw [Initial.Polynomial.eval]
    rfl
  · intro c _ hc
    have h : ∃ j, c j ≠ i := by
      by_contra! h
      exact hc (funext h)
    obtain ⟨j,hj⟩ := h
    have he (x : Points k) : t.layout.reading η (t.channel i) Δ L c x = 0 := by
      rw [Initial.Layout.reading]
      split
      · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [t.channel_eq,ite_eq_right hj,zero_mul]),
          zero_mul]
      rfl
    simp [he]
  · simp

theorem sum (i : Fin 2) (e : Freq) {f : Mass F u → ℝ} (hf : Tested f) :
    HasSum (fun k => multiplier e.val k / k.factorial * f (t.power i k)) (f (t.mode i e Δ)) := by
  obtain ⟨L,hL⟩ := hf
  simp_rw [hL,← t.moment_power]
  exact (t.exists_mode i e).choose_spec.2 Δ (by rw [sub_self,abs_zero]; exact t.pos.le) L

def source (i : Fin 2) {k : ℕ} (x : Points k) : Mass F u :=
  if Good t.q x then (∏ j, t.bump (x j) * (t.layout.unitAt x j).val^(-Δ)) •
    point η (t.layout.diagram (fun _ => i) x)
  else 0

theorem integral (i : Fin 2) (k : ℕ) {f : Mass F u → ℝ} (hf : Tested f) :
    f (t.power i k) = ∫ x : Points k, f (t.source i x) ∂Measure.pi (fun _ => cube) := by
  obtain ⟨L,hL⟩ := hf
  rw [hL]
  unfold power
  rw [Initial.Polynomial.eval]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change t.layout.reading η (t.channel i) Δ L (fun _ => i) x = f (t.source i x)
  rw [Initial.Layout.reading,hL,source]
  split
  · simp only [map_smul,_root_.smul_apply,smul_eq_mul,t.channel_eq,ite_true]
  simp

end Kit
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
