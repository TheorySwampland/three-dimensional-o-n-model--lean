module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push

/-! After the initial compression the field terms follow the
annular predictions. The root coordinate is driven by one new
source at each step, in the same linear response space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model

open Critical MeasureTheory Reference Meet.Reading
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedLaw)
open Recovery.Layer.Band.Tree (extent combine)
open Meet.Restart.Layer (advance)
open Annulus (Local Track tiled component_mem block_tiled tiled_bound)
open Symmetry (scalar scalar_block scalar_norm)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {A : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {v : Model Q Δ m A} {r : Spacing} {n t : ℕ} {F : LocalTest.regular v.fixed}
    {Y : ℕ → Field 2 → ℝ} {X : Field 2 → ℝ} {V : Field 2 → A → ℝ}

theorem Stage.push (h : v.Stage n X F.val V) (hx : Local r X) :
    v.Stage (combine m n) (X ∘ Sensor.D Δ m)
      (advance v.homogeneous v.estimates F).val (G Δ v.K v.W V) := by
  have hb := (hx.tiled n).scalar
  refine ⟨(v.contract v.u v.room.le v.narrow).update _ h.tangent,?_⟩
  have hs := Report.push F h.report v.actual v.system.normalized v.homogeneous v.estimates v.interior
    hb.measurable h.tangent.measurable (hb.pair h.tangent) h.tangent.centered
  rwa [← scalar_block,block_tiled] at hs

theorem Stage.bound (h : v.Stage n X F.val V) (hx : Local r X)
    {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 < κ) (hb : ∀ ω b, κ ≤ (v.W.law ω).mass b) :
    let μ := (normalizedLaw Q).toMeasure
    lpNorm F.val p v.q.toMeasure ≤ (width n:ℝ)^3 * lpNorm X p μ +
      κ⁻¹ * lpNorm (Variation V) p μ := by
  intro μ
  have h₁ : 1 ≤ p := by omega
  have hm := Annulus.tiled_mem v.system.normalized n (p := p) (hx.mem _ _)
  refine (Report.bound (F := F) h.report v.actual hp hκ hb
    (((hx.tiled n).scalar).mem _ _) (component_mem h.tangent.measurable h.tangent.bounded _ _)).trans ?_
  exact add_le_add ((scalar_norm v.system.normalized v.orthogonal hm
    (by exact_mod_cast h₁)).trans (tiled_bound v.system.normalized n (hx.mem _ _) h₁)) le_rfl

theorem Stage.track (h : v.Stage (extent m t) (Y 0) ((v.power (t+1)) F).val V)
    (hy : Track (normalizedLaw Q) Δ v.radius m Y) :
    ∃ U Z : ℕ → Field 2 → A → ℝ, U 0 = V ∧
      (∀ n, v.Direction (Z n)) ∧
      (∀ n p : ℕ, 0 < p → lpNorm (Variation (Z n)) p (normalizedLaw Q).toMeasure ≤
        4*(width (extent m (t+n+1)):ℝ)^3 * lpNorm (Y n) p (normalizedLaw Q).toMeasure) ∧
      (∀ n, U (n+1) = G Δ v.K v.W (U n) + Z n) ∧
      ∀ n, v.Stage (extent m (t+n)) (Y n) ((v.power (t+1+n)) F).val (U n) := by
  choose Z hz hc he using fun k =>
    v.correction (hy.scaled k) (hy.next k) (extent m (t+k+1))
  let U : ℕ → Field 2 → A → ℝ := Nat.rec V fun k W => G Δ v.K v.W W + Z k
  refine ⟨U,Z,rfl,hz,?_,fun _ => rfl,?_⟩
  · intro n p hp
    rw [← hy.norm v.system.normalized]
    exact hc n p hp
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    have hstep := ih.push (F := (v.power (t+1+n)) F) (hy.local n)
    have hw := he n _ _ hstep
    rw [Nat.add_succ (t+1),power,pow_succ',mul_apply_eq_comp]
    exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model
end
