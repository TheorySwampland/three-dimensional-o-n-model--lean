module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Trail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the private restart with the actual survey radius. Every
retained target is at the common top level, so all of its private
letters keep their ordinary physical position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory
open Joining.Experiment (Layout)
open Layer.Issue (source)
open Layer (Pixel)
variable {m n ℓ v R k : ℕ} {L : Layout m} {o : Space}
    {B U : Type}
local notation "L₁" => L.grow (k+1)
local notation "w" => Layout.radius m ℓ (k+1)
local notation "T₀" => Query L n (w) 0 v R o
local notation "T₁" => Query (L₁) n ℓ (k+1) v (8*R) o

open LayerBridge.Exterior (read)
open Raw (Draw Weight Evidence)
open Recovery.Letter (Word)
open Joining.Experiment.Layout (coercePattern coerce_measurable)
open Shield.Lattice (Scene)
open Frontier.Letter.Physical (common)
variable {σ : Layer.Sensor L} {σ₁ : Layer.Sensor ((L.grow (k+1)))}
    {g : Scene L ((Layout.radius m ℓ (k+1))) 0 v R o σ}
    {g₁ : Scene ((L.grow (k+1))) ℓ (k+1) v (8*R) o σ₁}
    {mask : Issue L n → Prop} {mask₁ : Issue ((L.grow (k+1))) n → Prop}
    {u : (Query L n ((Layout.radius m ℓ (k+1))) 0 v R o)} {d : ℕ}

local notation "X₀" => Draw L.region (L.State B U)
local notation "X₁" => Draw (Layout.region L₁) (Layout.State L₁ B U)
local notation "point₁" => point (L₁) ℓ (k+1)

open Recovery.Letter (Word)
open Frontier (Bounded)
open NonGaussian
open Spot (probes reweight Repeat)
open Real (exp)
variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {b : U → B} {s : List (History.Stage (Word B m × U))}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {k₀ r₀ last V : ℕ} {α δ β H z C : ℝ}
    {K : Frontier.Ordered ((L.grow (k+1))).Index (((L.grow (k+1))).letter B U) (Pattern 2 ((L.grow (k+1))).region)}
    {bias : Bias (Layer.Sensor.board σ₁ b)}
    {μ ν : Weight ((L.grow (k+1))).region (((L.grow (k+1))).State B U)}
    {a : (Query L n ((Layout.radius m ℓ (k+1))) 0 v R o) → (Draw L.region (L.State B U)) → ℝ}
    [MeasurableSpace.CountableOrCountablyGenerated ((Draw (Layout.region (L.grow (k+1))) (Layout.State (L.grow (k+1)) B U))) ((Draw (Layout.region (L.grow (k+1))) (Layout.State (L.grow (k+1)) B U)))]
local notation "R₁" => (8*R:ℕ)
local notation "T" => Query (L₁) s.length ℓ (k+1) v (R₁) o
local notation "S" => Query L s.length (w) 0 v R o
variable {mask₂ : Issue ((L.grow (k+1))) s.length → Prop}
  (G : Scene ((L.grow (k+1))) ℓ (k+1) v (((8*R:ℕ))) o σ₁)
  (c : Choice (((8*R:ℕ))) (ranks s.length (((8*R:ℕ)))) k₀ α δ β)
local notation "M" => G.mesh mask₂
local notation "F" => folder c G.positive G.raised mask₂

local notation "DL" => Zoom.onPath (M) (Lattice.plan (F) 1 (k+1+1-d) v) (Lattice.span (R₁) (ranks s.length (R₁)) k₀)
local notation "Q" => G.dossier d mask₂
local notation "ε₀" => exp (-(β*(R₁)))

variable [IsProbabilityMeasure μ.law] [IsProbabilityMeasure ν.law]

set_option maxHeartbeats 1400000 in
theorem renew (hd : Jump m (R₁) (ranks s.length (R₁)) k₀ d)
    (hr₀ : r₀ ≤ R₁)
    (h : Spot.Priced (Q) (DL) bias ξ K μ ν)
    (hc : History.Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (Layer.Sensor.board σ₁ b).Feeds K)
    (hs : Scene.Estimates (s := s) (Q) σ₁ b (DL) μ ν (theta (R₁)) (ε₀) (gain (R₁) δ))
    (hm : Frontier.Sample ξ (LayerBridge.Exterior.read (L₁).region) K ν.law)
    (ht : Frontier.Price ξ r₀ H z) (hz : 4*(((R₁):ℝ)^δ/2) ≤ z)
    (he : ε₀ ≤ exp (-H))
    (hj : ∀ i, (∫ x, (((Q) i).probe σ₁ b s ν).hit (theta (R₁)) x ∂ν.law) ≤ ε₀)
    {f : S → X₀ → ℝ} (hl : ∀ i, Nearby i (f i ∘ shrink L k b))
    (hb : ∀ i, Bounded (f i ∘ shrink L k b))
    (ha : ∀ i, (∫ x, f i (shrink L k b x) ∂ν.law) ≤ ε₀)
    {I : Finset (S)} (hI : Frontier.Batch (DL) 0 (I.map up)) :
    Frontier.moment μ.law (enlarge b f) (I.map up) ≤ gain (R₁) δ ^ I.card := by
  let D := course (F) 1 (k+1+1-d)
  have ho : G.Order mask₂ D := G.order_at c mask₂ _ _
  let e := renewal c G.positive (G.raised (n := s.length)) mask₂ (fun i => i.property.1) hd
  have hp : Spot.Priced (s := s) (Q) D bias ξ K μ ν :=
    ⟨h.tilted,h.base,h.scalar,h.lower⟩
  obtain ⟨A₀,n₀,hr⟩ := hs.reserve
  refine joint (mask₂ := mask₂) G c e hr₀ hp hc hξ hk
    (fun i hi => G.repeatAt b hc ho hd i (G.plan_stop c mask₂ i hi) _) ?_
    (fun i hi _ => hs.first i hi) hr (hs.lists _).2 hm ht hz he ?_ hl hb ha hI
  · rintro _ hi ⟨i,rfl⟩
    refine ⟨rfl,fun j hj => ?_⟩
    exact Scene.renew_top (g := G) (mask := mask₂) (b₀ := b) (hd := hd)
      (hu := G.plan_stop c mask₂ (up i) hi) hj
  intro i
  unfold probes
  rw [show reweight D μ ν i = ν from ite_eq_right (not_lt.mpr (G.positive_level c mask₂ i))]
  exact hj i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end

/-! Read every 39304th point of a crossing. The enlarged path
contains the full widths of the retained tasks and uses no more
steps than there are retained tasks. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Shield.Lattice (Mesh Space)
variable {X Y : Type} {r R u v : ℝ} {n m : ℕ} {p : Mesh X u n} {q : Mesh Y v m}
    {I J : Finset X} {e : X ↪ Y} {h : ℕ} {f : ℕ → Space}

theorem along (hd : ∀ j < h, dist (f j) (f (j+1)) ≤ 14*r)
    (a b : ℕ) (hb : a+b ≤ h) : dist (f a) (f (a+b)) ≤ b*(14*r) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
    exact (dist_triangle _ _ _).trans (add_le_add (ih (by omega)) (hd _ (by omega)))

set_option maxRecDepth 6000 in
theorem stride (hr : 0 < r) (hv : 4*39304*r ≤ R)
    (h : Zoom.Trail p r I) (hs : J ⊆ I) (hc : I.card ≤ J.card*39304)
    (he : ∀ i, q.center (e i) = p.center i) (hw : ∀ i, q.width i ≤ R) :
    Zoom.Trail q R (J.map e) := by
  obtain ⟨t,ht,f,hf,hi⟩ := h
  refine ⟨t/39304,by rw [card_map]; omega,fun j => f (j*39304),?_,?_⟩
  · intro j hj
    change dist (f (j*39304)) (f ((j+1)*39304)) ≤ _
    rw [Nat.succ_mul]
    refine (along hf _ 39304 (by omega)).trans ?_
    push_cast
    linarith only [hr,hv]
  intro i h'
  obtain ⟨x,hx,rfl⟩ := mem_map.mp h'
  obtain ⟨j,hj,hd⟩ := hi x (hs hx)
  let a := j/39304*39304
  have ha : a ≤ j := Nat.div_mul_le_self _ _
  have hb := along hf a (j-a) ((Nat.add_sub_of_le ha).trans_le hj)
  rw [Nat.add_sub_of_le ha] at hb
  have hl : ((j-a:ℕ):ℝ) ≤ 39304 := by exact_mod_cast (by unfold a; rw [Nat.mul_comm (j/39304),← Nat.mod_eq_sub_mul_div]; exact (Nat.mod_lt _ (by decide)).le : j-a ≤ 39304)
  refine ⟨j/39304,by omega,?_⟩
  rw [he]
  change dist (f a) _ + _ ≤ _
  linarith only [hb,hd,hw (e x),p.width_pos x,hv,hr,
    mul_le_mul_of_nonneg_right hl (show 0 ≤ 14*r by positivity),
    dist_triangle (f a) (f j) (p.center x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
