module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Ward.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Split
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Arc

/-! The order-zero mixed Ward law. On a fixed choice of labels
the direct sum generator acts by the difference between three
and the dimension of the selected label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward

open Critical Reference Finset Stress
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open UniqueCFT.Rigidity.Ward (Velocity drive slot WardLaw)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open Selection.Return.Local
open Response (jetGroup jetSpace jetComplete rate)
open Smooth (Available Label kernel Region separated positions)
open Axis.Mixed (labels mixed both left right left_both right_both)
open scoped Classical Topology

attribute [local instance] jetGroup jetSpace jetComplete

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)
    (V : Band.Spectrum s 3) (f : Short.Spin.Seed v)
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet 0)

local notation "I₀" => (Fin r ⊕ Fin 2)
local notation "E" => Jet ℂ 0
local notation "W" => labels p w (Short.Spin.label V f)
local notation "D" => both (rate a M w φ) ((3-Δ) • 1)
local notation "τ" => residue a.drift M a.experiment.zero
local notation "K" => normalizedKernel Q

theorem diagonal (i : I₀) (c : I₀ → E) :
    D c i = (3-(W i).energy) • c i := by
  cases i with
  | inl j =>
    change left r 0 (D c) j = ((3:ℝ)-3) • c (.inl j)
    rw [left_both,Response.zero_rate,_root_.zero_apply,Pi.zero_apply,sub_self,zero_smul]
  | inr j =>
    change right r 0 (D c) j = (3-Δ) • c (.inr j)
    rw [right_both]
    rfl

theorem expand (x : Region q) (c : Fin q → I₀ → E) :
    mixed a M W φ q x c =
      ∑ i : Fin q → I₀, τ (kernel a M (W ∘ i) x) • (∏ j, c j (i j)) := by
  unfold mixed
  exact sum_congr rfl fun _ _ => Response.zero_value a M φ _ _

theorem coefficient (c : Fin q → I₀ → E) (i : Fin q → I₀) (j : Fin q) :
    (∏ l, slot D c j l (i l)) = (3-(W (i j)).energy) • (∏ l, c l (i l)) := by
  rw [← mul_prod_erase _ (fun l => slot D c j l (i l)) (mem_univ j),
    ← mul_prod_erase _ (fun l => c l (i l)) (mem_univ j),slot,Function.update_self,
    diagonal a M p w V f φ,smul_mul_assoc]
  refine congrArg ((3-(W (i j)).energy) • ·) (congrArg (c j (i j) * ·) ?_)
  exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]

theorem action (x : Region q) (Y : Velocity) (c : Fin q → I₀ → E) :
    drive Y D (mixed a M W φ q) x c =
      ∑ i : Fin q → I₀, (-(∑ j, (W (i j)).energy * Y.scale (positions x j)) *
        τ (kernel a M (W ∘ i) x)) • (∏ j, c j (i j)) := by
  unfold drive
  simp_rw [expand a M p w V f φ,coefficient a M p w V f φ,smul_sum,← sum_sub_distrib,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_smul,← sub_smul,← sum_smul]
  refine congrArg (· • (∏ j, c j (i j))) ?_
  rw [neg_mul,Finset.sum_mul,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  change Y.scale (positions x j) * _ = _
  ring

theorem initial (ha : Available s) (h : Vertex.Joint Q) (hf : Full K Δ)
    (hΔ : 0 ≤ Δ) (hd : Δ < 1) (q : ℕ) [Nontrivial (Fin q)] :
    WardLaw D (mixed a M W φ q) := by
  intro x hx Y c
  have hs : x ∈ separated q := Response.region_separated (q := q) ▸ hx
  let Z : I₀ → Uniqueness.Rank.Radial.Wall.Read.space Q Δ :=
    Sum.elim s.vector (Stress.Fusion.Odd.Magnet.state K Δ)
  have hz (i : I₀) : Scalar (W i) (Z i) := by
    cases i with
    | inl j => exact cubic p w V j
    | inr j => exact spin V f hf hΔ hd j
  rw [action a M p w V f φ]
  simp_rw [expand a M p w V f φ]
  exact HasDerivAt.fun_sum fun i _ =>
    (deriv a M ha h (P := W ∘ i) (z := Z ∘ i) (fun j => hz (i j)) hs Y).smul_const
      (∏ j, c j (i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward
end
