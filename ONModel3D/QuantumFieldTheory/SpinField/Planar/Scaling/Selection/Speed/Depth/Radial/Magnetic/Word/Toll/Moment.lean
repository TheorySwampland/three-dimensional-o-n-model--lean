module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Post
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Broad

/-! All postprocessed coefficient moments contract, with the exact incoming normalization used also on null observation fibers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density)
open Magnetic.Word.Track (report Sides)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T : Finset Site} {a : Cell} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}

open PowerSeries WordJet
open Magnetic.Word.Trace (Post Near Path Support)
open Magnetic.Word.Profile (test unitSeries base)
open Magnetic.Word.Latent (Consistent)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k p : ℕ} {x : X}

open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Latent (value outcome_nonneg)
variable [MeasurableSpace A] {q : Letters A} {M ε : ℝ}

def moment (q : Letters A) (F : Kernel (↥S → A) I) (U : ℤ → Reference.Expansion ℕ A X)
    (s : ℕ) (i : ℤ) (x : X) (k p : ℕ) :=
  ∑ y, outcome q F y * |coeff k (density F U s i x y)|^p

theorem weighted (hu : Reads (entries q S) U s i) (hp : ∀ y, 0 < entries q S y)
    (F : Kernel (↥S → A) I) (x : X) (k : ℕ) (a : I) :
    outcome q F a * coeff k (density F U s i x a) = coeff k (evaluate U s i x F a) := by
  rw [evaluate_eq]
  have ht := Probe.read hu hp (fun y => F.mass y a) (fun y => F.nonneg y a) k x
  rw [hu] at ht
  refine ht.symm.trans (sum_congr rfl fun y _ => ?_)
  field_simp [(hp y).ne']

theorem contracts [Nonempty A] (hc : Consistent U)
    (hu : ∀ V, Reads (entries q V) U s i) (hp : ∀ V y, 0 < entries q V y)
    (h : Post G F) (k p : ℕ) (x : X) :
    moment q F U s i x k p ≤ moment q G U s i x k p := by
  obtain ⟨L,hL⟩ := post hc h
  refine Probe.push (fun b => outcome_nonneg q G b) L.nonneg L.one ?_ ?_ p
  · intro a
    have he := congrArg (coeff 0) (hL s i 0 a)
    simp only [map_sum,coeff_C_mul] at he
    change base (test U s i (fun y => F.mass y a)) = ∑ b, L.mass b a * base (test U s i (fun y => G.mass y b)) at he
    simp_rw [value (hu S) F,value (hu T) G] at he
    exact (sum_congr rfl fun _ _ => mul_comm ..).trans he.symm
  intro a
  have he := congrArg (coeff k) (hL s i x a)
  simp only [map_sum,coeff_C_mul,← weighted (hu T) (hp T) G,
    ← weighted (hu S) (hp S) F] at he
  exact (sum_congr rfl fun _ _ => by rw [mul_right_comm]; ring).trans he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
