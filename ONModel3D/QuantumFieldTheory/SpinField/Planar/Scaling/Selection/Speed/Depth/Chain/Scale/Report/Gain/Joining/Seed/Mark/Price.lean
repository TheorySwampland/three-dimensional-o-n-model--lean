module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Panel

/-! The renewal price is unchanged when the central observable
comes from a separate survey. Only the marked cases need a local
enclosure proof. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Frontier
open scoped Classical ProbabilityTheory

open Shield.Layer
open Layer.Sensor (board)
open Joining.History (Stage Disclosure)
open Layer.Spot (probes reweight Priced Repeat Enclosed Local)
open Raw (Draw Probe Weight)
open NonGaussian
open Raw.Exchange (beyond)
open Recovery.Letter (Word)
open scoped ENNReal

variable {B U : Type} {m : ℕ} {L : Experiment.Layout m} {b : U → B}
    {σ : Layer.Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T} {q : T → Spot L s.length}
    [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)}
    {d : Bias (board σ b)}
    {μ ν : Weight L.region (L.State B U)}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {w : T → Weight L.region (L.State B U)}
    {D : Frontier.Layout T}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Draw L.region (L.State B U)) (Draw L.region (L.State B U))]
    {J : Set T} {a : T → Draw L.region (L.State B U) → ℝ}
    {C : T → Finset (Finset T)} {θ : ℝ} {err : T → ℝ}

open Shield.Lattice (Mesh Space Archive Folder Choice Renewal course ratio theta gain)
open Real (exp)
variable {A : Type} [Fintype T] [Fintype A] [DecidableEq A]
    {r₀ k R m₀ pivot last N : ℕ} {c p α δ β A₀ : ℝ}
    {M : Mesh T R k} {u : ScaleMap M c r₀} {Y : Archive A}
    {F : Folder M Y p (ratio k (R^2) m₀)}

open Shield.Lattice (grid spacing)
open Shield.Tree (expense)

def amount (M : Mesh T R k) (α : ℝ) (i : T) :=
  expense grid (M.limit i) (Shield.Lattice.spacing (M.limit i) (R^2)) α (R^2)

theorem price (c₀ : Choice R k m₀ α δ β) (e : Renewal F)
    (g : Room q M u (course F pivot last))
    (h : Priced q (course F pivot last) d ξ K μ ν)
    (hc : Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (hq : ∀ i, (q i).Fits σ)
    (hr : Repeat q σ b (M.middle (e.use t) t) (course F pivot last)
      (M.limit t) (11*M.width t/30) t (reweight (course F pivot last) μ ν))
    (hf : t ∈ J → Enclosed hr (a t)) :
    Target (probes σ b s q (reweight (course F pivot last) μ ν)) (theta R)
      (e.alarm c₀ pivot last) J a (amount M α) t := by
  intro x
  split
  · exact Spot.block_price c₀ e g h hc hξ hk hq hr (hf ‹_›) x
  let V := probes σ b s q (reweight (course F pivot last) μ ν)
  let z := (e.band c₀ pivot last t).choose_spec
  let P := Raw.census (c₀.budget M) z (M.limit_pos t).le (Children (course F pivot last) t)
  have hj := fun i => (V i).bounded_hit (theta R)
  have hs := Spot.repeat_at (θ := theta R) (a := x) g h hc hξ hk hq hr (e.later t)
  exact P.cross (c₀.budget M).rate hj
    (hs.inner (c₀.budget M) z (M.limit_pos t).le
      (F.register pivot last _ (le_max_left _ _))
      (F.middle pivot last (pow_pos c₀.large _) (le_max_right _ _) (e.height t)
        (e.use t) (e.later t) (e.finer t)) hj)

omit [Fintype T] in
theorem cost_unit (c₀ : Choice R k m₀ α δ β) : theta R ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (Nat.one_le_cast.mpr c₀.large)) |>.trans_eq one_div_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end
