module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Stages

/-! At an odd integer mesh the reduced entrance has the actual
two-bit marginals. This identifies both the first masked update
and its signed directional term with the original lattice rules. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow

open Critical MeasureTheory Reference
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (child)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open Gain.Private (differential rows)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

private theorem mean_of_marginal {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    (a₀ : A) {P Q : I → Law (A × Tag.Bits)} (h : ∀ i, Tag.marginal (P i) = Tag.marginal (Q i))
    (F : (I → A × Tag.Bits) → ℝ)
    (hF : ∀ x y, (∀ j, (x j).2 = (y j).2) → F x = F y) :
    (Law.array P).mean F = (Law.array Q).mean F := by
  let G (b : I → Tag.Bits) := F (fun j => (a₀,b j))
  have hG : F = (fun y => G (fun j => (y j).2)) := funext fun y => hF _ _ fun _ => rfl
  rw [hG,Tag.array_mean,Tag.array_mean]
  simp only [h]

private theorem mask_bits {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A) (e : Tag.Gain)
    (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)
    (i : Site) {x y : Word (A × Tag.Bits) m} (h : ∀ j, (x j).2 = (y j).2) :
    Mask.update ψ f R e freq g m z t i x = Mask.update ψ f R e freq g m z t i y := by
  unfold Mask.update Draw.step
  refine congrArg _ (funext fun j => ?_)
  simp only [Draw.signals,Draw.reading,Draw.sample,Tag.mark,h]

private theorem stages_read {A : Type} [Fintype A] {L m : ℕ}
    (P : Recovery.Letter.Sensor A 0 L) (K : Site → Word A m → Law A)
    (n : ℕ) (σ : Ω) : (Gain.stages P m K n).read σ = (Tree.push K)^[n] (P.read σ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    rfl

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {A : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ε d : ℝ}

theorem integer_marginal (hS : IsRawField S) (h : Tag.Fits ν ε f R e d)
    (hψ : Stair.Interior ψ) (p : RealTest) (c : Spacing) (freq : ℝ) (L : ℕ) (σ : Ω) (i : Site) :
    let P := sensor (Tagged.tight h freq hψ) hS (Seed.scale ν S p c) L
    let Q := entrance ν S p c ψ (R 0) e freq (Real.log (width L))
    Tag.marginal (P.read σ i) = Tag.marginal (Q σ i) := by
  have hmesh : Speed.spacing (Real.log (width L)) = Meet.Restart.mesh L := by
    apply Subtype.ext
    change Real.exp (-Real.log (width L:ℝ)) = ((width L:ℝ))⁻¹
    rw [Real.exp_neg,Real.exp_log (Nat.cast_pos.mpr (width_pos L))]
  have hr := Vector.sensor_read (Tag.tests ψ f) (Tag.channel e R freq)
    (Tag.channel_continuous e R freq h.continuous) (Tag.tests_zero hψ h.zero)
    hS (Seed.scale ν S p c) L σ i
  change Tag.marginal ((sensor (Tagged.tight h freq hψ) hS (Seed.scale ν S p c) L).read σ i) =
    Tag.marginal (entrance ν S p c ψ (R 0) e freq (Real.log (width L)) σ i)
  refine (congrArg Tag.marginal hr).trans ?_
  rw [entrance,Tag.channel,Tag.marginal_response,Tag.marginal_response]
  refine congrArg (e.law freq) (funext fun j => ?_)
  simp only [Tag.extra,Tag.tests,Seed.scale,signal,Seed.input,Observation.sample,hmesh,
    Seed.translate_component,mul_assoc]

variable {J : Type} [Fintype J]

theorem integer_update (hS : IsRawField S) (h : Tag.Fits ν ε f R e d)
    (hψ : Stair.Interior ψ) (p : RealTest) (c : Spacing) (freq : ℝ) (L : ℕ)
    (g : J → RealTest) (m : ℕ) (z t : ℝ) (n : ℕ) (σ : Ω) :
    let P := sensor (Tagged.tight h freq hψ) hS (Seed.scale ν S p c) L
    let Q := entrance ν S p c ψ (R 0) e freq (Real.log (width L))
    let K := Mask.update ψ f R e freq g m z t
    (Tree.push K)^[n+1] (Q σ) = (Gain.stages P m K (n+1)).read σ := by
  intro P Q K
  have he : Tree.push K (Q σ) = Tree.push K (P.read σ) := by
    funext i
    ext a
    simp only [Tree.push,Law.bind_mass]
    exact mean_of_marginal (Classical.choice (R 0).nonempty)
      (fun j => (integer_marginal hS h hψ p c freq L σ (child m i j)).symm)
      (fun y => (K i y).mass a) (fun _ _ hb =>
        congrArg (fun l : Law (A × Tag.Bits) => l.mass a)
          (mask_bits ψ f R e freq g m z t i hb))
  rw [stages_read,Function.iterate_succ_apply,Function.iterate_succ_apply,he]

theorem integer_direction (hS : IsRawField S) (h : Tag.Fits ν ε f R e d)
    (hψ : Stair.Interior ψ) (p : RealTest) (c : Spacing) (freq : ℝ) (L : ℕ)
    (g : J → RealTest) (m : ℕ) (z t : ℝ) (n : ℕ)
    (V : Ω → A × Tag.Bits → ℝ) (σ : Ω) (a : A × Tag.Bits) :
    let P := sensor (Tagged.tight h freq hψ) hS (Seed.scale ν S p c) L
    let Q := entrance ν S p c ψ (R 0) e freq (Real.log (width L))
    let K := Mask.update ψ f R e freq g m z t
    Gain.Private.output m K (Gain.stages P m K n) V σ a =
      differential (fun j => (Tree.push K)^[n] (Q σ) (child m 0 j))
        (rows (radius m L n) m V σ) (fun y => (K 0 y).mass a) := by
  intro P Q K
  cases n with
  | zero =>
    simp only [Gain.Private.output,Gain.stages,Function.iterate_zero_apply,differential]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    refine congrArg (_ * ·) (mean_of_marginal (Classical.choice (R 0).nonempty)
      (fun j => integer_marginal hS h hψ p c freq L σ (child m 0 j)) _ ?_)
    intro x y hxy
    apply congrArg (fun l : Law (A × Tag.Bits) => l.mass a)
    apply mask_bits ψ f R e freq g m z t 0
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hj,hxy j]
  | succ n =>
    have he : (Tree.push K)^[n+1] (Q σ) = (Gain.stages P m K (n+1)).read σ :=
      integer_update hS h hψ p c freq L g m z t n σ
    rw [he]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow
end
