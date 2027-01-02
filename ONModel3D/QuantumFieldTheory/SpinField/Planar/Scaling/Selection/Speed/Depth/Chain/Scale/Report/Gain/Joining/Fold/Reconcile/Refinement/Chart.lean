module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Widen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Read

/-! Undo the normalization at one measured tone. This scalar chart has the actual base value and the positive coefficients of the chosen terminal layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Refinement

open Filter Network Meet Finset Real WordJet PowerSeries
open Meet.Weight (actual start Room)
open Magnetic.Word.Layer (load chart)
open scoped Classical Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {C₀ H β : ℝ} {A w : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → X → Direction} {a : Arm.Rate}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone}
    {U : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}

def scalar (β : ℝ) (U : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone))
    (s : ℕ) (t : F.Tone) (x : X) :=
  C (load F β t) * Profile.ray ((Table.eval t).compFormalMultilinearSeries (U s)) x

omit [FiniteDimensional ℝ X] in
theorem scalar_coeff (s : ℕ) (t : F.Tone) (k : ℕ) (x : X) :
    coeff k (scalar β U s t x) = load F β t * U s k (fun _ => x) t := by
  rw [scalar,coeff_C_mul,Profile.ray,coeff_mk]
  rfl

theorem argument {T : FormalMultilinearSeries ℝ X X} (hT : T 0 = 0)
    (s : ℕ) (t : F.Tone) (k : ℕ) (x : X) :
    coeff k (Lag.replace T (scalar β U s t) x) =
      load F β t * (U s).comp T k (fun _ => x) t := by
  unfold scalar
  rw [Lag.replace_mul hT (Arm.Graded.constant _) (Profile.ray_graded _),
    Lag.replace_constant hT,Lag.replace_ray hT,coeff_C_mul,Profile.ray,coeff_mk,linear_compose]
  rfl

omit [FiniteDimensional ℝ X] in
theorem zero (hz : Layer.Records l F β A r z)
    (v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)) :
    ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ A s → ∀ x : X,
      coeff 0 (scalar β (Magnetic.raw (chart F) z A N v) s t x) = r s t := by
  filter_upwards [hz.active] with s hs t ht x
  rw [scalar_coeff,show Magnetic.raw (chart F) z A N v s 0 (fun _ => x) =
    Selection.Path.origin (Magnetic.raw (chart F) z A N v s) from
      congrArg _ (Subsingleton.elim _ _),Magnetic.origin_raw]
  simp only [hs t ht,mul_inv_cancel_left₀ (Layer.load_pos ..).ne']

theorem positive (h : Arm.Stage l F A N p r a C₀ H) (hr : Room l w A N)
    (hm : Layer.Matches l (chart F) A N (Layer.weigh F β (Arm.layers p)) v C₀)
    (z : ℕ → Table.Map F.Tone) (k : ℕ) (hk : k ≠ 0) :
    ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ A s → ∀ x : X,
      coeff k (scalar β (Magnetic.raw (chart F) z A N v) s t x) = coeff k (p s (N s) t x) := by
  filter_upwards [hm.current hr z k hk,h.graded,hr.depths C₀ h.initial] with s hs hg hd t ht x
  have hp := hg t ht (N s) (mem_Icc.mpr ⟨(Weight.start_mono h.initial ht).trans hd,le_rfl⟩)
  simp only [scalar_coeff,hs _ t,ite_eq_left ht,mul_inv_cancel_left₀ (Layer.load_pos ..).ne']
  exact hp.diagonal k x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Refinement
end
