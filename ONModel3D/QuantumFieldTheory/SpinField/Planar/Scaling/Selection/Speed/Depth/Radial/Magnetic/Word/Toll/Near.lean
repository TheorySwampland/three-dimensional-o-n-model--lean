module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Result

/-! Read the initial local record on its actual translated cylinder. The contraction to the smaller record is uniform in the private output alphabet. -/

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

omit [Fintype A] [MeasurableSpace A] in
theorem project {V : Finset Site} {H : Kernel (↥V → A) I} {hv : V ⊆ S}
    (he : F.mass = H.mass ∘ Meet.Reading.project hv) : Post H F := by
  let L : Kernel I I := {
    mass := fun a b => if a = b then 1 else 0
    nonneg := fun _ _ => by split <;> simp
    one := fun _ => by simp }
  refine ⟨L,fun y a => ?_⟩
  simp only [L,he,Function.comp_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rfl

theorem raw (hu : Reads (entries q S) U s i) (hp : ∀ y, 0 < entries q S y)
    (F : Kernel (↥S → A) I) (k p : ℕ) (x : X) :
    moment q F U s i x k p ≤ ∑ y, entries q S y *
      |U i S y s k (fun _ => x) / entries q S y|^p := by
  refine Probe.push (fun y => (hp y).le) F.nonneg F.one (fun _ => rfl) ?_ p
  intro a
  have he := Probe.read hu hp (fun y => F.mass y a) (fun y => F.nonneg y a) k x
  rw [Latent.value hu F] at he
  exact he

theorem packed {v : Site} (hv : ‖v‖ ≤ exp (B*(j:ℝ))) :
    v ∈ box ⌊exp (((B+1:ℕ):ℝ)*(1+j:ℝ))⌋₊ := by
  refine mem_box_norm.mpr (hv.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)))
  exact Nat.le_floor (Probe.fits B j)

theorem power (h : n ≤ j^B) :
    (n:ℝ) ≤ (1+j:ℝ)^(B+1) := by
  have hn : (n:ℝ) ≤ (j:ℝ)^B := by exact_mod_cast h
  exact hn.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.le_succ _)))

def Closed (z : ℤ → Letters A) (U : ℤ → Reference.Expansion ℕ A X)
    (s j k p B : ℕ) (M : ℝ) : Prop :=
  ∀ (i : ℤ), i.natAbs ≤ B*j → ∀ {S : Finset Site} {I : Type} [Fintype I]
    (F : Kernel (↥S → A) I), Near B j F → ∀ x : X, ‖x‖ ≤ 1 →
      ∀ d ≤ k, moment (z i) F U s i x d p ≤ M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
