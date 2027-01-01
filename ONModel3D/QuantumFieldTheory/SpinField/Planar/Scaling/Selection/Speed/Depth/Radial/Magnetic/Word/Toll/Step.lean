module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Uniform

/-! Choose a common one-step accuracy for the whole admissible time interval and all private observation kernels. -/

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

def Updates [MeasurableSingletonClass A] (l : Filter ℕ) (u : ℕ → ℕ) (K : Channel (width m) A)
    (z : ℕ → ℤ → Letters A) :=
  ∀ B : ℕ, ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ B*u s → K.push (z s i) = z s (i+1)

def Pays (K : Channel (width m) A) (z : ℤ → Letters A)
    (U : ℤ → Reference.Expansion ℕ A X) (s j k p B : ℕ) : Prop :=
  ∀ (i : ℤ) {S : Finset Site} {I : Type} [Fintype I] (F : Kernel (↥S → A) I),
    Support B j i (K.support S) → Support B j (i+1) S → ∀ x : X, ‖x‖ ≤ 1 →
    ∑ y, outcome (z i) (advance K F) y *
      |coeff k (density (advance K F) U s i x y) -
       coeff k (density F U s (i+1) x y)|^p ≤ 1

theorem balance (C : ℝ) (p : ℕ) :
    ∃ M : ℕ, ∀ j : ℕ, 1 ≤ j → Collar.base j ^ M *
      (2^p * (exp (C*j) + exp (C*j))) ≤ 1 := by
  let A : ℝ := 2^p*2
  obtain ⟨M,hM⟩ := exists_nat_gt (C+A)
  refine ⟨M,fun j hj => ?_⟩
  have he : A ≤ exp A := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have h₀ : 0 ≤ A := by unfold A; positivity
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  rw [← two_mul,← mul_assoc ((2:ℝ)^p),Collar.base_pow]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_left hj' h₀,
    mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg (α := ℝ) j)]

variable [MeasurableSingletonClass A]

set_option maxHeartbeats 800000 in
theorem paid (hj : Tendsto u l atTop) (ht : Long l u T₀)
    (hw : Whole l (Probe.scale u) T₀ z U)
    (hp : ∀ s i S y, 0 < entries (z s i) S y)
    (hu : ∀ s i S, Reads (entries (z s i) S) U s i)
    (hr : Updates l u K z)
    (hf : Survey.Forward l (Probe.scale u) T₀ K U) (k p B : ℕ) :
    ∀ᶠ s in l, Pays K (z s) U s (u s) k (p+1) B := by
  obtain ⟨C,_,hc⟩ := Track.wide hj ht hw hp hu k (2*p+1) B
  obtain ⟨M,hM⟩ := balance C (2*p+1)
  filter_upwards [ht B,hc,hr B,hf k (B+1) (Nat.succ_pos B) M,hj.eventually_ge_atTop 1]
    with s hs h₁ h₂ h₃ h₄ i S I _ F hi hi' x hx
  have ha := h₃ i (Track.window_bound (Nat.le_succ B) hi.1) (by have := hi.1; omega)
    (by have := hi'.1; omega) (by have := hi.1; omega) x hx
  rw [Probe.window_eq] at ha
  have hN := hi'.2.trans (Critical.Cut.box_subset
    (Nat.cast_le.mp ((Probe.fits B (u s)).trans (Nat.le_ceil _))))
  exact one_step hN ha (h₂ i hi.1) (hu s i _) (hp s i _) (hu s (i+1) _) (hp s (i+1) _)
    (upper (hu s i _) (h₁ i hi.1 x hx _ hi.2 (advance K F)))
    (upper (hu s (i+1) _) (h₁ (i+1) hi'.1 x hx _ hi'.2 F))
    (pow_nonneg (Collar.base_pos _).le _) (hM _ h₄)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
