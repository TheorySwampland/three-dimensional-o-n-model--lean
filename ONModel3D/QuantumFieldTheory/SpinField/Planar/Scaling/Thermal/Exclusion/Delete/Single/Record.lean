module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Inside

/-! A joint sign and wall test is paired with its global reflection.
Although the test on one sign need not be invariant, this sum is
invariant under every common reflection of the far sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open Arm (BondState connected)
open XY.Current (internalBonds mem_internal)
open Colour (Leg)
open LayerBridge.Twist (graphWeight)
open Stress.Fixed.Construction.WallGate (region mem_region)
open Stress.Fixed.Construction.WallGate.Angle (start stop)
open Arm.Uncolored (reflect turn)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Arm.Uncolored (even Compatible IsRecord)
open Critical.AxialComparison (adjustSign)
open scoped Classical

variable {A S U V Λ : Finset Site} {w : BondState A} {q : Site → Site} {z : Site}
  {k : Leg} {J L : LatticeBond → ℝ} {F : SpinConfiguration 2 → ℝ}

def test (J : LatticeBond → ℝ) (w : BondState A) (k : Leg) (U V : Finset Site)
    (F : SpinConfiguration 2 → ℝ) (a : ↥Λ → Circle) : ℝ :=
  portion J w k U V (read k.1 a) * F (read k.1 a)

def display (w : BondState A) (k : Leg) (U V : Finset Site)
    (F : SpinConfiguration 2 → ℝ) (a : ↥Λ → Circle) : ℝ :=
  if Absent w k U V (read k.1 a) then F (read k.1 a) else 0

theorem continuous_test (hJ : 0 ≤ J) (hd : Disjoint U V) (hf : Continuous F)
    (w : BondState A) (k : Leg) :
    Continuous (test (Λ := Λ) J w k U V F) :=
  ((continuous_portion hd hJ w k).comp (continuous_read Λ k.1)).mul
    (hf.comp (continuous_read Λ k.1))

theorem likelihood_inv (ha : A ⊆ Λ) (J : LatticeBond → ℝ) (w : BondState A)
    (i : Fin 2) (a : ↥Λ → Circle) :
    likelihood J w (read i a⁻¹) = likelihood J w (read i a) := by
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun e _ => ?_
  obtain ⟨hx,hy⟩ := mem_internal.mp e.property
  have h (x) (hx : x ∈ A) : (read i a⁻¹ x).val j =
      (read i a x).val j * (if j = i then -1 else 1) :=
    read_global a ⟨x, ha hx⟩ i j
  by_cases hij : j = i <;> simp [Bond.opening, h _ hx, h _ hy, hij]

theorem even_test (ha : A ⊆ Λ) (J : LatticeBond → ℝ) (w : BondState A)
    (k : Leg) (U V : Finset Site) (F : SpinConfiguration 2 → ℝ) (a : ↥Λ → Circle) :
    even (test J w k U V F) a =
      even (display w k U V F) a * likelihood J w (read k.1 a) := by
  have he (b : ↥Λ → Circle) :
      test J w k U V F b = display w k U V F b * likelihood J w (read k.1 b) := by
    unfold test portion display
    split <;> simp [mul_comm]
  rw [even, even, he, he, likelihood_inv ha, add_mul]

theorem display_eq (hw : DependsOn F ((S \ A : Finset Site) : Set Site))
    {a b : ↥Λ → Circle}
    (hF : ∀ x ∈ S \ A, read k.1 a x = read k.1 b x)
    (hU : ∀ x ∈ contacts w k.1 U V, read k.1 a x = read k.1 b x) :
    display w k U V F a = display w k U V F b := by
  have he : Absent w k U V (read k.1 a) ↔ Absent w k U V (read k.1 b) :=
    forall_congr' fun x => forall_congr' fun hx => by simp only [Bond.signed, hU x hx]
  unfold display
  rw [hw hF]
  exact if_congr he rfl rfl

theorem even_support (hg : Layout A S U V) (hS : S ⊆ Λ)
    (hw : DependsOn F ((S \ A : Finset Site) : Set Site)) (J : LatticeBond → ℝ)
    (w : BondState A) (k : Leg) (a b : ↥Λ → Circle)
    (h : ∀ x ∈ region Λ S, a x = b x) :
    even (test J w k U V F) a = even (test J w k U V F) b := by
  have ha := hg.contains.trans hS
  have he {u v : ↥Λ → Circle} (hv : ∀ x ∈ region Λ S, u x = v x) :
      ∀ x ∈ S, read k.1 u x = read k.1 v x :=
    fun x hx => read_eq u v ⟨x,hS hx⟩ _ (hv _ (mem_region.mpr hx))
  have hu {u v : ↥Λ → Circle} (hv : ∀ x ∈ S, read k.1 u x = read k.1 v x) :
      display w k U V F u = display w k U V F v :=
    display_eq hw (fun x hx => hv x (Finset.mem_sdiff.mp hx).1)
      (fun x hx => hv x (hg.contains (hg.near (mem_contacts.mp hx).1)))
  rw [even_test ha, even_test ha, even, even, hu (he h),
    hu (u := a⁻¹) (v := b⁻¹) (he (fun i hi => congrArg Inv.inv (h i hi))),
    likelihood_depends J w (fun x hx => he h x (hg.contains hx))]

theorem Grouping.display_flip (g : Grouping w k.1 U V q z) (hg : Layout A S U V)
    (hS : S ⊆ Λ) (hw : DependsOn F ((S \ A : Finset Site) : Set Site))
    (a : ↥Λ → Circle) (r : ↥Λ → Bool) :
    even (display w k U V F) (Arm.Uncolored.flip (g.lift (hg.contains.trans hS)) r a) =
      even (display w k U V F) a := by
  let b := Arm.Uncolored.flip (g.lift (hg.contains.trans hS)) r a
  let c : ↥Λ := ⟨z, hS (hg.contains g.common)⟩
  have hh (x : ↥Λ) (hx : q x.val = z) : b x = reflect (r c) (a x) := by
    have he : g.lift (hg.contains.trans hS) x = c := Subtype.ext hx
    exact congrArg (fun v => reflect (r v) (a x)) he
  have hu {u v : ↥Λ → Circle} (he : ∀ x : ↥Λ, q x.val = z → u x = v x) :
      display w k U V F u = display w k U V F v := by
    apply display_eq hw
    · intro x hx
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
      exact read_eq u v ⟨x,hS ha⟩ _ (he _ (g.far x hb))
    · intro x hx
      have hm := hg.contains (hg.near (mem_contacts.mp hx).1)
      exact read_eq u v ⟨x,hS hm⟩ _ (he _ (g.contact hg.near hg.far hx))
  change display w k U V F b + display w k U V F b⁻¹ = _
  cases hr : r c
  · have he (x : ↥Λ) (hx : q x.val = z) : b x = a⁻¹ x := by rw [hh x hx, hr]; rfl
    have he' (x : ↥Λ) (hx : q x.val = z) : b⁻¹ x = a x := by
      rw [Pi.inv_apply, he x hx, Pi.inv_apply, inv_inv]
    rw [hu he, hu he', add_comm, even]
  · have he (x : ↥Λ) (hx : q x.val = z) : b x = a x := by rw [hh x hx, hr]; rfl
    rw [hu he, hu (u := b⁻¹) (v := a⁻¹) (fun x hx => congrArg Inv.inv (he x hx)), even]

theorem Grouping.compatible (g : Grouping w k.1 U V q z) (hg : Layout A S U V)
    (hS : S ⊆ Λ) (a : ↥Λ → Circle) (hn : even (test J w k U V F) a ≠ 0) :
    Compatible (region Λ U) (g.lift (hg.contains.trans hS)) a := by
  intro x hx
  let y := g.lift (hg.contains.trans hS) x
  have he : XY.im (a x) < 0 ↔ XY.im (a y) < 0 := by
    by_cases h : test J w k U V F a = 0
    · have h' : test J w k U V F a⁻¹ ≠ 0 := by
        intro hz
        exact hn (by rw [even, h, hz, zero_add])
      have hq := g.same hg.disjoint (mul_ne_zero_iff.mp h').1 x.val (mem_region.mp hx) true
      change 0 < (read k.1 a⁻¹ x.val).val k.1 ↔ 0 < (read k.1 a⁻¹ y.val).val k.1 at hq
      simpa [vertical, XY.im] using hq
    · have hq := g.same hg.disjoint (mul_ne_zero_iff.mp h).1 x.val (mem_region.mp hx) false
      change (read k.1 a x.val).val k.1 < 0 ↔ (read k.1 a y.val).val k.1 < 0 at hq
      simpa only [vertical] using hq
  change adjustSign (XY.im (a x)) = adjustSign (XY.im (a y))
  exact if_congr he rfl rfl

theorem Grouping.isRecord (g : Grouping w k.1 U V q z) (hg : Layout A S U V)
    (hS : S ⊆ Λ) (hJ : 0 ≤ J) (hl : ∀ e ∈ internalBonds S, L e = J e)
    (hc : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hw : DependsOn F ((S \ A : Finset Site) : Set Site)) :
    IsRecord (region Λ S) (region Λ U) (start Λ) (stop Λ) (fun e => L e.val)
      (g.lift (hg.contains.trans hS)) (even (test J w k U V F)) := by
  have hf := continuous_test (Λ := Λ) hJ hg.disjoint hc w k
  have hn (a : ↥Λ → Circle) : 0 ≤ test J w k U V F a :=
    mul_nonneg (portion_nonneg hJ _ _ _ _ _) (hp _)
  refine ⟨fun x _ => mem_region.mpr (hg.contains (g.maps x.val)),
    fun a => add_nonneg (hn a) (hn a⁻¹), hf.add (hf.comp continuous_inv),
    even_support hg hS hw _ _ _, g.compatible hg hS, ?_⟩
  intro a r
  have ha := hg.contains.trans hS
  rw [even_test ha, even_test ha, g.display_flip hg hS hw, mul_assoc, mul_assoc]
  exact congrArg (_ * ·) (g.cancel_angle hg hS hl a r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
