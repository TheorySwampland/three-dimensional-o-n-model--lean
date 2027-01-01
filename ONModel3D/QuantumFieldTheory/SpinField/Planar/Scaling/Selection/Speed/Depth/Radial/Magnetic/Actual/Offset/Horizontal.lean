module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Horizontal

/-! Control measured multilinear coefficients on every
normalized test localized around a moving site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (gap)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N : ℕ} {K : Channel k A} {u : Letters A} {κ : ℝ} {D : Detector A X}
    {l g : Filter ℕ} {w J : ℕ → ℝ} {p z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {Z : ℕ → Letters A} (h : Linked l w m K u κ D p (Chain.Scale.Report.layers Z))


open Window
open Chain.Scale.Report (layers)
open Reverse (normAt)
variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι] {b : Module.Basis ι ℝ X}
    {e : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ i, ℕ → X → Reverse.Row A (S i)}

local notation "α" => size D p (layers Z) w m
local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D.pull K)


open Meet.Weight (actual)
open Integrability (cap edge)

def Throughout (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ) (z : ℕ → ℤ → Letters A)
    (W : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ n : ℕ, ∃ d : ℕ, ∀ j B : ℕ, ∀ δ > (0:ℝ), ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ N : ℕ, (N:ℝ) ≤ Real.exp (B*window a s) → ∀ f : Reverse.Test A N, Based (z s i) j d B (length a s) f →
      ‖coefficient W n s i N f‖ ≤ Real.exp (δ * window a s)

set_option maxHeartbeats 1500000 in
theorem horizontal
    (ha : Ray.Aligned g (layers Z) b D e G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hr : Compare.Response l (actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (actual w J) t R)
    (hs : J ≤ fun s => (cap S s:ℝ)) {a : ℕ → ℝ}
    (hp : PositiveScale l a) (ho : window a =O[l] fun s => (actual w J s:ℝ))
    (hc : Located (sections l w J) (fun k => length a (base k)) (fun k => Z (row k))
      (S := fun k => S (row k)) (fun k => G (row k))) :
    Throughout l a (actual w J) (layers Z) ((Test.tests A).cylinders.words t R) := by
  intro n
  have hz : Ray.priced g Z G := by simpa only [layers,move,add_zero,Int.toNat_natCast] using ha.priced
  have hz' : Ray.priced (sections l w J) (fun k => Z (row k))
      (S := fun k => S (row k)) (fun k => G (row k)) := by
    intro k
    obtain ⟨m',a',C,hC,he⟩ := hz k
    exact ⟨m',a',C,hC,(sections_move hw hJ hl).eventually he⟩
  obtain ⟨d,hd⟩ := restore (directions X) hz' hc (n+1)
  refine ⟨d,fun j B δ hδ => ?_⟩
  let W := (Test.tests A).cylinders.words t R
  let P (s : ℕ) (i : ℤ) (M : ℕ) (f : Reverse.Test A M) :=
    i.natAbs ≤ actual w J s → (i+1).natAbs ≤ actual w J s →
    ‖coefficient W n s i M f‖ ≤ Real.exp (δ * window a s)
  have hu : ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
      ∀ M : ℕ, (M:ℝ) ≤ Real.exp (B*window a s) → ∀ f : Reverse.Test A M,
      Based (Z (Row.index w J s i)) j d B (length a s) f → P s i M f := by
    refine select hp (fun s i => Z (Row.index w J s i)) j d B ?_
    intro i L hL f htest
    have hs' := (Integrability.broad_index hw hJ hs hl hp ho hL).mono fun s hu => hu (i.val s)
    let F := measured_rows G
    have hb' : ∀ k ≤ n+1, Slow l a
        (fun s => functional F (fun r => Row.index w J r (i.val r)) L f s k) :=
      fun k hk => Bound.slow (F := F) (S := S) (z := Z) hp i.val (hd j k hk) hL hs' htest
    have hb := slow_exp hp (composition hp (mild hr.growth hp i) hb').norm hδ
    filter_upwards [hb,edge hx hr i] with s hb hc hi hi'
    unfold W
    rw [coeff_eq,hc hi hi',Row.rows]
    rw [functional,Green.observe,← Orbit.observe_comp] at hb
    exact hb
  filter_upwards [hu] with s hu i hi hj hk M hm f hf
  exact hu i hi M hm f (by rw [Row.index,ite_eq_left hj]; exact hf) hj hk


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
