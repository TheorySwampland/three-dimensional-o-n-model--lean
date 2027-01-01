module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Absorb

/-! Uniform density moments on every power-sized panel with
exponentially bounded displacement, throughout the visit. -/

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
open Integrability (cap absorb)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
local notation "τ" => StatisticalMechanics.move

def Moments (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ) (z : ℕ → ℤ → Letters A)
    (W : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ n p B : ℕ, ∀ δ > (0:ℝ), ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ N : ℕ, (N:ℝ) ≤ window a s^B →
    ∀ y ∈ box ⌊Real.exp (B*window a s)⌋₊, ∀ U ⊆ τ y (box N), ∀ v : Fin (n+1) → X, (∀ j, ‖v j‖ ≤ 1) →
      (∑ x, entries (z s i) U x * |W i U x s (n+1) v / entries (z s i) U x|^p) ≤
        Real.exp (δ * window a s)

set_option maxHeartbeats 1500000 in
theorem moments
    (ha : Ray.Aligned g (layers Z) b D e G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (Weight.actual w J) t R)
    (hs : J ≤ fun s => (cap S s:ℝ)) {a : ℕ → ℝ}
    (hp : PositiveScale l a) (ho : window a =O[l] fun s => (actual w J s:ℝ))
    (hc : Located (sections l w J) (fun k => length a (base k)) (fun k => Z (row k))
      (S := fun k => S (row k)) (fun k => G (row k))) :
    Moments l a (actual w J) (layers Z) ((Test.tests A).cylinders.words t R) := by
  intro n p B δ hδ
  obtain ⟨d,hd⟩ := horizontal h ha hw hJ hl hr hx hs hp ho hc n
  obtain ⟨c,hc',ha'⟩ := Integrability.absorb hp d p hδ
  obtain ⟨H,hH,he⟩ := bounds B
  filter_upwards [hd (Word.Density.order d p) H c hc',ha',hp.large]
    with s hs hs' ht i hi hj hk N hN y hy U hU v hv
  obtain ⟨hn,hr',hm⟩ := he a s ht N hN
  have hi' := hi.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hH) (zero_le_one.trans ht))
  have hh : Homogeneous (layers Z s i) := by
    simpa only [row,Equiv.symm_apply_apply,layers] using hc.fixed (Nat.pairEquiv (s,move i s))
  have hq := positive (h.source.floor s i) h.lower
  have he := estimate hq (hs i hi' hj hk _ hm) hh hn (Critical.Cut.box_subset hr' hy)
    (move_inside hy le_rfl) hU v hv
  exact (Word.Density.all_moments he (fun x => (hq U x).le) (total _ _)
    (Real.exp_pos _).le (Real.exp_pos _).le).trans hs'



end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
