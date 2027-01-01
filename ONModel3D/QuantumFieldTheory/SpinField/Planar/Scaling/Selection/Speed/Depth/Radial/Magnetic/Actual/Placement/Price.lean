module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Guess

/-! Time translation of the primal and dual prices of a finite
substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement

open Filter Finset Reference Asymptotics
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Residual (slice slot after Inside Budget)
open Jet (Fields Laws Series Solvers)
open Word.Arm (Sampling)
open Update.Power (Pair)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m N n : ℕ} {K : Channel (width m) A}
    {κ r : ℝ} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {β : Group3 →* Equiv.Perm A} {g l : Filter ℕ} {y : ℕ → ℝ}
    {R S j : ℕ → ℕ} {p q : Time → Letters A} {Z : ℕ → ℕ → Letters A}
    {D : Detector A X} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hz : ∀ s i, Lower (Z s i) κ} {hh : ∀ s i, Homogeneous (Z s i)}
    {u : ∀ n, Sampling X (n+1)} {w : Solvers Z S X}
    {Y : Fields X Z} {F : Laws A X S} {x : ℕ → X}
    {hq : ∀ s, Lower (q s) κ} {hq' : ∀ s, Homogeneous (q s)}

variable (h : Point l g y R j p q Z D x)
    (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)

local notation "H" => field hκ hz Y R j y x n
local notation "G" => row F R j y x n
local notation "U" => force hc hκ hz Y F R j y x n
local notation "S₁" => S ∘ j


section
variable {I : Type} {f : Filter I} {t : I → ℝ} {s : I → ℕ} {p q p' q' : I → Letters A}
    {V W : ∀ i, Pair A (s i)} {k : ℕ}

omit [Nonempty A] in
theorem transfer (hv : Budget f t p q V n k)
    (hp : ∀ᶠ i in f, p' i = p i) (hq : ∀ᶠ i in f, q' i = q i)
    (h : ∀ᶠ i in f, W i = V i) :
    Budget f t p' q' W n k := by
  obtain ⟨a,hv⟩ := hv
  refine ⟨a,fun K hK => ?_⟩
  obtain ⟨d,hd,hv⟩ := hv K hK
  refine ⟨d,hd,?_⟩
  filter_upwards [hv,hp,hq,h] with i hv hp hq h
  rwa [hp,hq,h]

end

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem pair_eq (s : Time) (hi : Inside R j s) :
    Stream.pair (S := S₁) H G s =
    Jet.curve (Jet.point hκ (hz (j s.1)) (Y (j s.1) (x s.1))
      (F (j s.1) (x s.1)) (slot R j s)) n (y s.1^8) := by
  rw [← Polynomial.pair,Stream.pair,row,hi.step]
  rfl

include h z in
theorem small (n : ℕ) : ∃ k ≥ 2, ∀ B > (0:ℝ),
    Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) q (q ∘ after) (S := fun s => S (j s.1))
      (fun s => Stream.pair (S := S₁) (field hκ hz Y R j y x n) (row F R j y x n) s) 7 k := by
  have hv (i : ℕ) := (z.stage i).tame z.built
  obtain ⟨k,hk,hu⟩ := Residual.pull h.scale h.room h.tends h.bounded
    (Polynomial.leading_tame (N := n) («U» := Jet.input hκ hz Y F) (fun i _ => hv i))
    8 7 (by decide)
  refine ⟨k,hk,fun B hB => transfer (hu B hB) (h.letters B hB) (h.following B hB) ?_⟩
  filter_upwards [h.interior B] with s hi
  rw [pair_eq s hi,Polynomial.curve_eq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement
end
