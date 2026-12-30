module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Single
import Mathlib.Tactic.Ring

/-! Carry paired exchanges through a whole chain. Its common list of
local corrections sums to the exact log probability differences. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open Meet.Prefix (collect)
open Meet.Taylor (logChange)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}
    {ν : ProbabilityMeasure Ω} {V : Finset Site}

open Meet.Reading (Hilbert)
open Tier (drop exch Slim lo Glides Stair through)
open NonGaussian Filter
open Real (exp)
open scoped Topology

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {O : Sensor B 0 L} {p : Letters B} {κ δ d d' A A' M : ℝ}
    {h : Reported ν p O κ δ} {hh : Homogeneous p} {k n : ℕ}
    {f g : Payment X} {Z Z' : Hilbert p}

theorem settle (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k →
      ∃ d > (0:ℝ), ∃ A > (0:ℝ),
    ∀ {B X : Type} [Fintype B] [Fintype X] [Nonempty B] [Nonempty X]
      [MeasurableSpace B] [MeasurableSingletonClass B] {L L' : ℕ} {p q : Letters B}
      {O : Sensor B 0 L} {O' : Sensor B 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
      {b : X → B} {δ : ℝ}
      (h : Reported ν p O κ δ) (h' : Reported ν q O' κ δ) (hh : Homogeneous p) (hh' : Homogeneous q),
      Reads D O b → Reads D' O' b → δ ≤ δ₀ →
      ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
        {P : Sensor F 0 L} {Q : Sensor F 0 L'} {a : X → F} {r : Route B F},
        Walk D D' b P Q a r → O = coarse P r.kernel → O' = coarse Q r.kernel →
        Suitable r P κ δ → Suitable r Q κ δ →
        ∃ f g : Payment X, Total ν D D' b κ δ r.length f g ∧
          Journey h hh D b (2*k) d (r.length * A) f P O a b (fun z => (r.kernel z).mass) direct ∧
          Journey h' hh' D' b (2*k) d (r.length * A) g Q O' a b (fun z => (r.kernel z).mass) direct := by
  obtain ⟨δ₀,hδ₀,hrise⟩ := single hν
  refine ⟨δ₀,hδ₀,fun κ hκ hκ' k hk => ?_⟩
  obtain ⟨d,hd,U,hU,hrise⟩ := hrise κ hκ hκ' k hk
  refine ⟨d,hd,U,hU,?_⟩
  intro B X _ _ _ _ _ _ L L' p q O O' D D' b δ h h' hh hh' hb hb' hδ F _ _ _ _ P Q a r w
  have hk' : 1 ≤ 2*k := by omega
  induction w with
  | @last F _ _ _ _ P Q a K g g' =>
    intro he he' hp hq
    change O = coarse P K at he
    change O' = coarse Q K at he'
    change Regular P K κ δ at hp
    change Regular Q K κ δ at hq
    have x := Item.mk (ν := ν) g g' (fun _ => by simp) hp hq
    have hx := hrise (hp.stair h (under_last he)) hh hδ (under_last he) g
    have hy := hrise (hq.stair h' (under_last he')) hh' hδ (under_last he') g'
    rw [through_direct,← he] at hx
    rw [through_direct,← he'] at hy
    simp only [Route.kernel,Route.length,Nat.cast_one,one_mul]
    exact ⟨_,_,x.total,hx,hy⟩
  | @next F C _ _ _ _ _ _ _ _ P Q a c K r g g' _ ih =>
    intro he he' hp hq
    change Regular P K κ δ ∧ Suitable r (coarse P K) κ δ at hp
    change Regular Q K κ δ ∧ Suitable r (coarse Q K) κ δ at hq
    change O = coarse P (fun f => (K f).bind r.kernel) at he
    change O' = coarse Q (fun f => (K f).bind r.kernel) at he'
    rw [← Tier.coarse_bind] at he he'
    obtain ⟨f,g₀,hfg,hu,hv⟩ := ih he he' hp.2 hq.2
    have x := Item.mk (ν := ν) g g' (fun z => (r.kernel z).total) hp.1 hq.1
    have hx := hrise (hp.1.stair h (under_channel he)) hh hδ (under_channel he) g
    have hy := hrise (hq.1.stair h' (under_channel he')) hh' hδ (under_channel he') g'
    have hs : ((r.length+1 : ℕ):ℝ)*U = U + r.length*U := by push_cast; ring
    simp only [Route.length,hs]
    exact ⟨_,_,hfg.cons x,hx.add hu hb hk',hy.add hv hb' hk'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
