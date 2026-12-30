module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Journey

/-! One probability floor works for every intermediate letter of the
fixed positive chain. The same floor works on both sides. -/

@[expose] public section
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

open Recovery.Letter.Restart (Repeated)
open Tier (Under)

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem under_last {J : F → Law B} (e : O = coarse P J) :
    Under (coarse P J) O direct := by
  subst O
  refine ⟨fun _ _ => by unfold direct; split <;> simp,fun _ => by simp [direct],?_⟩
  intro σ i y
  simp [direct]

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem under_channel {J : F → Law B} (e : O = coarse P J) :
    Under P O (fun f => (J f).mass) := by
  subst O
  exact ⟨fun f z => ((J f).positive z).le,fun f => (J f).total,fun _ _ _ => rfl⟩

omit [Fintype F] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem through_direct (J : F → Law B) : through J direct = fun f => (J f).mass := by
  funext f z
  simp [through,direct]

variable [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]

omit [Nonempty B] in
theorem Regular.stair [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (hp : Regular P K κ δ) (h : Reported ν p O κ δ) (hr : Under (coarse P K) O T) :
    Stair ν p P K O (fun z => T z.2) κ δ :=
  ⟨h,Tier.under_snd hr,hp.repeated,hp.fine,hp.rough,hp.masks (Tier.earlier 0)⟩

def Suitable : ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F],
    Route B F → Sensor F 0 L → ℝ → ℝ → Prop
  | _, _, _, _, _, @Route.last _ _ _ _ _ _ _ K, P, κ, δ => Regular P K κ δ
  | _, _, _, _, _, @Route.next _ _ _ _ _ _ _ _ _ _ _ _ K r, P, κ, δ =>
    Regular P K κ δ ∧ Suitable r (coarse P K) κ δ

theorem suitable (r : Route B F) : ∃ κ₀ > (0:ℝ),
    ∀ {L : ℕ} {P : Sensor F 0 L} {κ δ : ℝ}, κ ≤ κ₀ → Repeated L P.read →
      Floor P κ → r.Valid P δ → Suitable r P κ δ := by
  induction r with
  | @last F _ _ _ _ K =>
    obtain ⟨a,ha,hm⟩ := Tier.kernel_floor K
    refine ⟨a,ha,?_⟩
    intro L P κ δ hκ hr hf hv
    have hC : Floor (coarse P K) κ := fun σ i c =>
      (P.read σ i).bind_lower K (fun w x => hκ.trans (hm w x)) c
    exact ⟨hr,hf,hC,hv⟩
  | @next F C _ _ _ _ _ _ _ _ K r ih =>
    obtain ⟨a,ha,hm⟩ := Tier.kernel_floor K
    obtain ⟨t,ht,ih⟩ := ih
    refine ⟨min a t,lt_min ha ht,?_⟩
    intro L P κ δ hκ hr hf hv
    have hC : Floor (coarse P K) κ := fun σ i c =>
      (P.read σ i).bind_lower K (fun w x => (le_min_iff.mp hκ).1.trans (hm w x)) c
    change Tier.Masks P (coarse P K) δ ∧ r.Valid (coarse P K) δ at hv
    exact ⟨⟨hr,hf,hC,hv.1⟩,ih (le_min_iff.mp hκ).2 (Tier.coarse_repeated hr K) hC hv.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
