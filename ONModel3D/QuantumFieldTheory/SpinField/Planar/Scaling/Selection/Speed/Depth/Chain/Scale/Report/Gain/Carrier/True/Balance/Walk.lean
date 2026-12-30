module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Route

/-! Two chains of reports on one record alphabet. A step specifies the
joint law of its two letters and the final output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open scoped Classical

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}

/-- A deterministic reading of the record. -/
def Reads (D : Sensor X 0 L) (P : Sensor F 0 L) (a : X → F) : Prop :=
  ∀ σ i (g : F → ℝ), (D.read σ i).mean (fun x => g (a x)) = (P.read σ i).mean g

/-- The output channel may be deterministic after the last step. -/
def Grade (D : Sensor X 0 L) (P : Sensor F 0 L) (K : F → Law C) (T : C → B → ℝ)
    (a : X → F) (c : X → C) (b : X → B) : Prop :=
  ∀ σ i (g : F → C → B → ℝ), (D.read σ i).mean (fun x => g (a x) (c x) (b x)) =
    (P.read σ i).mean fun f => (K f).mean fun z => ∑ y, T z y * g f z y

theorem Grade.lift {E : Sensor W 0 L} {π : W → X} (h : Grade D P K T a c b)
    (e : Reads E D π) : Grade E P K T (a ∘ π) (c ∘ π) (b ∘ π) := by
  intro σ i g
  exact (e σ i (fun x => g (a x) (c x) (b x))).trans (h σ i g)

theorem duo_mean (P : Sensor F 0 L) (K : F → Law C) (σ i) (g : F × C → ℝ) :
    ((duo P K).read σ i).mean g = (P.read σ i).mean fun f => (K f).mean fun z => g (f,z) := by
  rw [Law.mean,Fintype.sum_prod_type]
  simp only [Law.mean,duo,mul_sum,mul_assoc]

theorem Grade.both (h : Grade D P K T a c b) (ht : ∀ z, ∑ y, T z y = 1) :
    Reads D (duo P K) (fun x => (a x,c x)) := by
  intro σ i g
  rw [duo_mean]
  simpa only [← sum_mul,ht,one_mul] using h σ i (fun f z _ => g (f,z))

theorem Grade.atom (h : Grade D P K T a c b) (σ i f z y) :
    ∑ x with (a x,c x,b x) = (f,z,y), (D.read σ i).mass x =
      (P.read σ i).mass f * (K f).mass z * T z y := by
  have he := h σ i fun u v w => if (u,v,w) = (f,z,y) then 1 else 0
  simp only [Law.mean,mul_ite,mul_one,mul_zero,Prod.mk.injEq,ite_and] at he
  rw [sum_filter]
  simpa [ite_and,mul_assoc] using he

/-- The two input laws use the same chain and exactly the same projections. -/
inductive Walk (D : Sensor X 0 L) (D' : Sensor X 0 L') (b : X → B) :
    ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F],
      Sensor F 0 L → Sensor F 0 L' → (X → F) → Route B F → Prop
  | last {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      {P : Sensor F 0 L} {Q : Sensor F 0 L'} {a : X → F} {K : F → Law B}
      (h : Grade D P K (fun z y => if z = y then 1 else 0) a b b)
      (h' : Grade D' Q K (fun z y => if z = y then 1 else 0) a b b) : Walk D D' b P Q a (.last K)
  | next {F C : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
      {P : Sensor F 0 L} {Q : Sensor F 0 L'} {a : X → F} {c : X → C} {K : F → Law C} {r : Route B C}
      (h : Grade D P K (fun z => (r.kernel z).mass) a c b)
      (h' : Grade D' Q K (fun z => (r.kernel z).mass) a c b)
      (t : Walk D D' b (coarse P K) (coarse Q K) c r) : Walk D D' b P Q a (.next K r)

variable [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F] {r : Route B F}

theorem Walk.lift {E : Sensor W 0 L} {E' : Sensor W 0 L'} {π : W → X}
    (h : Walk D D' b P Q a r) (e : Reads E D π) (e' : Reads E' D' π) :
    Walk E E' (b ∘ π) P Q (a ∘ π) r := by
  induction h with
  | last h h' => exact .last (h.lift e) (h'.lift e')
  | next h h' _ ih => exact .next (h.lift e) (h'.lift e') ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
