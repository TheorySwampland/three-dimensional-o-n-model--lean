module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Scalar

/-! Control the tangent correction and the signed scalar projection throughout the track. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed

open Critical MeasureTheory Reference
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local Prediction Track fraction shrink shrink_eq within beyond band
  tiled component_mem add_tangent variation_cost)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent)
open Meet.Reading (Hilbert)
open Carrier.Balance (NormLE FixedOn)
open Spectrum (Base Admitted)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n k j r t : ℕ} {q : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {x : Base β K q} {F : Hilbert q}
    {R s : Spacing} {α κ d D c C b B e E : ℝ}
    {H X Z : Field 2 → ℝ} {V : Field 2 → A → ℝ} {Y : ℕ → Field 2 → ℝ}

open Letter.Packet.Field.Annulus (block_tiled tiled_bound)
open Letter.Packet.Field.Symmetry (scalar scalar_block signed_scalar_norm)
open Recovery.Layer.Band.Tree (combine)

namespace Scene
variable {v : Scene x R κ}

theorem Stage.push (h : v.Stage n X F V) (hx : Local s X) :
    v.Stage (combine m n) (X ∘ Letter.Packet.Sensor.D v.Δ m)
      (x.step F) (G v.Δ K v.W V) := by
  have hb := (hx.tiled n).scalar
  refine ⟨v.contract.update _ h.tangent,?_⟩
  have hs := Packet.push (hk := x.fixed) F h.report v.actual v.conformal x.homogeneous x.interior
    hb.measurable h.tangent.measurable (hb.pair h.tangent) h.tangent.centered
  rwa [← scalar_block,block_tiled] at hs

theorem Stage.bound (h : v.Stage n X F V) (hx : Local s X)
    {p : ℕ} (hp : 2 ≤ p) (hκ : 0 < κ) :
    let μ := v.μ.toMeasure
    lpNorm F p q.toMeasure ≤ (width n:ℝ)^3 * lpNorm X p μ +
      κ⁻¹ * lpNorm (Variation V) p μ := by
  intro μ
  have h₁ : 1 ≤ p := by omega
  have hm := Annulus.tiled_mem v.conformal n (p := p) (hx.mem _ _)
  refine (Packet.bound x.fixed (F := F) h.report v.actual hp hκ v.floor
    (((hx.tiled n).scalar).mem _ _) (component_mem h.tangent.measurable h.tangent.bounded _ _)).trans ?_
  exact add_le_add ((signed_scalar_norm v.conformal v.signed hm
    (by exact_mod_cast h₁)).trans (tiled_bound v.conformal n (hx.mem _ _) h₁)) le_rfl

theorem Stage.track (h : v.Stage (extent m t) (Y 0) ((x.step^(t+1)) F) V)
    (hy : Annulus.Track v.μ v.Δ R m Y) :
    ∃ U Z : ℕ → Field 2 → A → ℝ, U 0 = V ∧
      (∀ n, v.Direction (Z n)) ∧
      (∀ n p : ℕ, 0 < p → lpNorm (Variation (Z n)) p v.μ.toMeasure ≤
        4*(width (extent m (t+n+1)):ℝ)^3 * lpNorm (Y n) p v.μ.toMeasure) ∧
      (∀ n, U (n+1) = G v.Δ K v.W (U n) + Z n) ∧
      ∀ n, v.Stage (extent m (t+n)) (Y n) ((x.step^(t+1+n)) F) (U n) := by
  choose Z hz hc he using fun k =>
    v.correction (hy.scaled k) (hy.next k) (extent m (t+k+1))
  let U : ℕ → Field 2 → A → ℝ := Nat.rec V fun k W => G v.Δ K v.W W + Z k
  refine ⟨U,Z,rfl,hz,?_,fun _ => rfl,?_⟩
  · intro n p hp
    rw [← hy.norm v.conformal]
    exact hc n p hp
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    have hstep := ih.push (F := (x.step^(t+1+n)) F) (hy.local n)
    have hw := he n _ _ hstep
    rw [Nat.add_succ (t+1),pow_succ',mul_apply_eq_comp]
    exact hw

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed
end
