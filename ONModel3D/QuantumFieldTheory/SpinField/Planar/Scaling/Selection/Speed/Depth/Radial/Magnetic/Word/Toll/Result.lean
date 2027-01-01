module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Asymptotic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Cost

/-! The local cost, true one-step update and screened determinant estimates imply uniform subexponential moments for all polynomial-length paths. -/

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
    (hj : Tendsto u l atTop) (ht : Long l u T₀)
    (hw : Whole l (Probe.scale u) T₀ z U)
    (ho : Actual.Offset.Moments l (Probe.scale u) T₀ z U)
    (hp : ∀ s i S y, 0 < entries (z s i) S y)
    (hu : ∀ s i S, Reads (entries (z s i) S) U s i)
    (hc : Consistent U) (hr : Updates l u K z)
    (hf : Survey.Forward l (Probe.scale u) T₀ K U)
    (hd : Track.Controlled K l u z U)

include hj ht hw ho hp hu hc hr hf hd

set_option maxHeartbeats 1200000 in
theorem coefficient : ∀ k p B : ℕ, 1 ≤ B → ∀ ε > (0:ℝ),
    ∀ᶠ s in l, Price K (z s) U s (u s) k p B (exp (ε*u s)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p B hB ε he
    cases p with
    | zero =>
      refine Eventually.of_forall fun s _ _ _ _ _ _ F _ x _ => ?_
      simp only [moment,pow_zero,mul_one,total]
      exact one_le_exp_iff.mpr (by positivity)
    | succ p =>
      cases k with
      | zero =>
        refine Eventually.of_forall fun s _ _ _ _ _ _ F _ x _ => ?_
        rw [start]
        exact one_le_exp_iff.mpr (by positivity)
      | succ k =>
        have hh := (eventually_all_finset (range (k+1))).mpr fun d h =>
          ih d (mem_range.mp h) ((p+1)*2) B hB _ (half_pos (half_pos he))
        filter_upwards [hh,hr B,hd (k+1) (p+1) 0 B hB (Nat.succ_pos p),
          paid hj ht hw hp hu hr hf (k+1) p B,
          local_bound hj ht ho hp hu hc (k+1) (p+1) B (half_pos he),
          local_bound hj ht ho hp hu hc (k+1) ((p+1)*2) B (half_pos (half_pos he)),
          hj.eventually (absorb (factor k (p+1)) (half_pos he)),
          hj.eventually (polynomial B (p+1) he)]
          with s h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ n hn i S I _ F h x hx
        exact (prefix_bound (hp s) (hu s) hc h₂ h₃ h₄ h₅ h₆
          (fun d hd => h₁ d (mem_range_succ_iff.mpr hd))
          (one_le_exp_iff.mpr (by positivity)) (one_le_exp_iff.mpr (by positivity))
          h₇ h hn hx).trans (h₈ n hn)

theorem cost : Trace.Cost l u K U := by
  intro k p B hB ε he
  have hh := (eventually_all_finset (range (k+1))).mpr fun d _ =>
    coefficient hj ht hw ho hp hu hc hr hf hd d p B hB _ (half_pos he)
  filter_upwards [hh,hj.eventually (absorb ((k+2:ℝ)^(p+1)) he)]
    with s hs ht n hn i S I _ F h x hx
  exact (aggregate (hu s i S) (one_le_exp_iff.mpr (by positivity))
    (fun d hd => hs d (mem_range_succ_iff.mpr hd) n hn i F h x hx)).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
