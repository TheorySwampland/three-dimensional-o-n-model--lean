module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Trail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Flight

/-! A common positive chain of channels, independent of the input law.
A mixed estimate at each adjacent pair of reports gives a flight with a
single lower bound for all intermediate probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

section
variable {F B C : Type} [Fintype F] [Fintype B] [Fintype C] {L : ℕ}

theorem coarse_bind (P : Sensor F 0 L) (K : F → Law C) (J : C → Law B) :
    coarse (coarse P K) J = coarse P fun w => (K w).bind J := by
  have he : (coarse (coarse P K) J).read = (coarse P fun w => (K w).bind J).read :=
    funext fun σ => funext fun i => (P.read σ i).bind_assoc K J
  generalize coarse (coarse P K) J = Q at *
  generalize (coarse P fun w => (K w).bind J) = R at *
  cases Q
  cases R
  cases he
  rfl

theorem kernel_floor [Nonempty F] [Nonempty C] (K : F → Law C) :
    ∃ κ > (0:ℝ), ∀ w c, κ ≤ (K w).mass c := by
  obtain ⟨z,_,hz⟩ := exists_min_image univ (fun x : F × C => (K x.1).mass x.2) univ_nonempty
  exact ⟨_,(K z.1).positive z.2,fun w c => hz (w,c) (mem_univ _)⟩

theorem coarse_repeated {P : Sensor F 0 L} (hr : Repeated L P.read) (K : F → Law C) :
    Repeated L (coarse P K).read := fun σ i => congrArg (fun q => Law.bind q K) (hr σ i)

theorem under_snd {P : Sensor F 0 L} {O : Sensor B 0 L} {K : F → Law C} {T : C → B → ℝ}
    (h : Under (coarse P K) O T) : Under (duo P K) O fun x b => T x.2 b := by
  refine ⟨fun x => h.nonneg x.2,fun x => h.total x.2,fun σ i b => ?_⟩
  rw [h.read,Fintype.sum_prod_type_right]
  change (∑ c, (∑ w, (P.read σ i).mass w * (K w).mass c) * T c b) = _
  simp only [sum_mul]
  rfl

end

/-- A nonempty list of strictly positive channels. -/
inductive Route (B : Type) [Fintype B] :
    ∀ (F : Type) [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F], Type 1
  | last {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      (K : F → Law B) : Route B F
  | next {F C : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
      (K : F → Law C) (rest : Route B C) : Route B F

variable {B : Type} [Fintype B]

def Route.kernel : ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F],
    Route B F → F → Law B
  | _, _, _, _, _, @Route.last _ _ _ _ _ _ _ K => K
  | _, _, _, _, _, @Route.next _ _ _ _ _ _ _ _ _ _ _ _ K r => fun w => (K w).bind r.kernel

def Route.length : ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F],
    Route B F → ℕ
  | _, _, _, _, _, @Route.last _ _ _ _ _ _ _ _ => 1
  | _, _, _, _, _, @Route.next _ _ _ _ _ _ _ _ _ _ _ _ _ r => r.length + 1

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] {L : ℕ}

/-- Every mixed report along the positive chain has the local estimate. -/
def Route.Valid : ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F],
    Route B F → Sensor F 0 L → ℝ → Prop
  | _, _, _, _, _, @Route.last _ _ _ _ _ _ _ K, P, δ => Masks P (coarse P K) δ
  | _, _, _, _, _, @Route.next _ _ _ _ _ _ _ _ _ _ _ _ K r, P, δ =>
    Masks P (coarse P K) δ ∧ r.Valid (coarse P K) δ

theorem Route.flight {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (r : Route B F) : ∃ κ₀ > (0:ℝ), ∀ {L : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters B} {P : Sensor F 0 L}
      {κ δ : ℝ}, κ ≤ κ₀ → Repeated L P.read → Floor P κ → r.Valid P δ →
      Reported ν p (coarse P r.kernel) κ δ →
      Flight ν p (coarse P r.kernel) κ δ r.length P (fun w => (r.kernel w).mass) := by
  induction r with
  | @last F _ _ _ _ K =>
    refine ⟨1,one_pos,?_⟩
    intro L ν p P κ δ _ hr hf hv h
    change Reported ν p (coarse P K) κ δ at h
    change Masks P (coarse P K) δ at hv
    have f : Flight ν p (coarse P K) κ δ 0 (coarse P K) (fun a b => if a = b then 1 else 0) := .last
    have he : (fun w => (K w).mass) = through K (fun a b => if a = b then 1 else 0) := by
      funext w b
      simp [through]
    change Flight ν p (coarse P K) κ δ (0+1) P (fun w => (K w).mass)
    rw [he]
    exact .next ⟨h,under_snd f.under,hr,hf,h.floor,hv (earlier 0)⟩ f
  | @next F C _ _ _ _ _ _ _ _ K r ih =>
    obtain ⟨a,ha,hm⟩ := kernel_floor K
    obtain ⟨b,hb,ih⟩ := ih
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro L ν p P κ δ hκ hr hf hv h
    have hC : Floor (coarse P K) κ := fun σ i c =>
      (P.read σ i).bind_lower K (fun w x => (le_min_iff.mp hκ).1.trans (hm w x)) c
    change Masks P (coarse P K) δ ∧ r.Valid (coarse P K) δ at hv
    change Reported ν p (coarse P fun w => (K w).bind r.kernel) κ δ at h
    change Flight ν p (coarse P fun w => (K w).bind r.kernel) κ δ (r.length + 1) P
      (through K fun w => (r.kernel w).mass)
    rw [← coarse_bind] at h ⊢
    have f := ih (le_min_iff.mp hκ).2 (coarse_repeated hr K) hC hv.2 h
    exact .next ⟨h,under_snd f.under,hr,hf,hC,hv.1 (earlier 0)⟩ f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
