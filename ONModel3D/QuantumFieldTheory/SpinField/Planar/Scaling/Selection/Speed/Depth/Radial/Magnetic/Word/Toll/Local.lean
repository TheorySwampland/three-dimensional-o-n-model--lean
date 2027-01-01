module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Near

/-! A single local moment bound works at every position of every admissible path, through the prescribed degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k p : ℕ} {x : X}
    {q : Letters A} {M ε : ℝ}

open Filter Real
open Magnetic.Word.Track (Long)
open Magnetic.Actual.Integrability (Whole)
variable {l : Filter ℕ} {u T₀ : ℕ → ℕ} {z : ℕ → ℤ → Letters A}
variable [Nonempty A] [MeasurableSingletonClass A]

theorem local_bound (hj : Tendsto u l atTop) (ht : Long l u T₀)
    (hw : Actual.Offset.Moments l (Probe.scale u) T₀ z U)
    (hp : ∀ s i S y, 0 < entries (z s i) S y)
    (hu : ∀ s i S, Reads (entries (z s i) S) U s i) (hc : Consistent U)
    (k p B : ℕ) (he : 0 < ε) :
    ∀ᶠ s in l, Closed (z s) U s (u s) k p B (exp (ε*u s)) := by
  filter_upwards [ht B,hj.eventually_ge_atTop 1,
    (eventually_all_finset (range (k+1))).mpr (fun d _ => hw d p (B+1) _ (half_pos he))]
    with s hs h₀ hh i hi S I _ F hf x hx d hd
  obtain ⟨v,hv,n,hn,T,hT,a,G,hG⟩ := hf
  refine (contracts hc (hu s i) (hp s i) (project hG) d p x).trans ?_
  cases d with
  | zero =>
    rw [start]
    exact one_le_exp_iff.mpr (by positivity)
  | succ d =>
    have hw' := hh d (mem_range.mpr (by omega)) i (Track.window_bound (Nat.le_succ B) hi)
      (by omega) (by omega)
    rw [Probe.window_eq] at hw'
    have h₁ : (1:ℝ) ≤ u s := by exact_mod_cast h₀
    exact (raw (hu s i T) (hp s i T) G _ _ x).trans
      ((hw' n (power hn) v (packed hv) T hT (fun _ => x) (fun _ => hx)).trans
        (exp_le_exp.mpr (by nlinarith)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
