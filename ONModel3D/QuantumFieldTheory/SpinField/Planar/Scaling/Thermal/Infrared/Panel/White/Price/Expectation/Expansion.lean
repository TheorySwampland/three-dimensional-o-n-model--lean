module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Expectation.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Expectation.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Debit

/-! Expand the debit using the finite joint law and the possible microcell tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory StatisticalMechanics
open Equator.Window.Ramp.Budget.Geometry Equator.Window.Ramp.Budget.Plan.Scale
open scoped BigOperators
variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}

def cellFactor (K : ℝ) (i : ℕ) (S : Finset (Site × ℕ)) (p : Site × ℕ) : ℝ :=
  t.debitConstant K *
    N^(Q ν t.r N (t.height p.2) - Q ν t.r N (t.height i) + 4*t.σ) *
    (1 + ∑ q ∈ S.erase p,
      Price.kernel (N^(t.height (i+1))) (3/2-2*t.α) p.1 q.1)

private def encode (r : ℕ) (p : Site × ℕ) : Site × ℕ := (cell r p.1,p.2)
private def decode (r : ℕ) (p : Site × ℕ) : Site × ℕ := (corner r p.1,p.2)

private theorem encode_decode (p : Site × ℕ) : encode t.r (decode t.r p) = p :=
  Prod.ext (cell_corner t.size.positive _) rfl

private theorem cellFactor_image (K : ℝ) (i : ℕ) (S : Finset (Site × ℕ)) (p : Site × ℕ) :
    t.debitFactor K i (S.image (decode t.r)) (decode t.r p) = t.cellFactor K i S p := by
  let f := decode t.r
  have hf : Function.Injective f := fun a b h =>
    (t.encode_decode a).symm.trans ((congrArg (encode t.r) h).trans (t.encode_decode b))
  unfold debitFactor cellFactor
  rw [← image_erase hf, sum_image hf.injOn]
  simp only [f, decode, cell_corner t.size.positive]

theorem cellFactor_nonneg (K : ℝ) (i : ℕ) (S : Finset (Site × ℕ)) (p : Site × ℕ) :
    0 ≤ t.cellFactor K i S p :=
  (t.cellFactor_image K i S p) ▸ t.debitFactor_nonneg K i _ _

def debitTable (U : Finset Site) (i : ℕ) (x : Site) := t.debitPositions U i x ×ˢ range i

def debitTest (K : ℝ) (U : Finset Site) (i : ℕ) (x : Site) (S : Finset (Site × ℕ))
    (w : t.Ω U × t.Stops U) : ℝ :=
  (t.debitEvent U i x S).indicator (fun _ => ∏ p ∈ S, t.cellFactor K i S p) w

private theorem debitTest_nonneg (K : ℝ) (U : Finset Site) (i : ℕ) (x : Site)
    (S : Finset (Site × ℕ)) (w : t.Ω U × t.Stops U) :
    0 ≤ t.debitTest K U i x S w := by
  exact Set.indicator_nonneg (fun _ _ => prod_nonneg fun p _ => t.cellFactor_nonneg K i S p) w

theorem debit_expansion (K : ℝ) (i : ℕ) (ω : t.Ω U) (z : t.Stops U) :
    (∑ a ∈ t.selected ω, t.debit K ω i a z) ≤
      9 * ∑ x ∈ U.image (cell t.r), ∑ S ∈ (t.debitTable U i x).powerset.erase ∅,
        t.debitTest K U i x S (ω,z) := by
  classical
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun a => (ω.2 a).val) (t.cellDraw_injective ω).injOn ?_ ?_
    (fun x _ _ => mul_nonneg (by norm_num) (sum_nonneg fun S _ => t.debitTest_nonneg K U i x S (ω,z)))
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact t.selected_position ha
  · intro a ha
    by_cases hact : a ∈ t.active ω i z
    · rw [t.debit_active K ω hact]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      let x := (ω.2 a).val
      let H := Record.inside t (location t.r ω a) i (t.prior ω z i)
      have hold (p : Site × ℕ) (hp : p ∈ H) :
          p.2 < i ∧ ∃ b ∈ t.selected ω, p.1 = location t.r ω b ∧ p.2 = (z b).val :=
        t.prior_origin ω (mem_filter.mp hp).1
      have hin_h (p : Site × ℕ) (hp : p ∈ H) : encode t.r p ∈ t.debitTable U i x := by
        obtain ⟨hage,b,hb,hloc,hz⟩ := hold p hp
        have he : cell t.r p.1 = (ω.2 b).val := hloc ▸ location_cell t.size.positive ω b
        have hsep : cell t.r p.1 ≠ x := by
          intro he'
          have hba := t.cellDraw_injective ω (he.symm.trans he')
          have hactive := ((t.mem_active ω).mp hact).2
          rw [← hba, ← hz] at hactive
          exact (not_le_of_gt hage) hactive
        have hpar : corner t.r (cell t.r p.1) ∈ t.parent (corner t.r x) i := by
          rw [he]
          change location t.r ω b ∈ t.parent (location t.r ω a) i
          rw [← hloc]
          exact (mem_filter.mp hp).2
        have hm : cell t.r p.1 ∈ U.image (cell t.r) := by
          rw [he]
          exact t.selected_position hb
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hm,hsep,hpar⟩,mem_range.mpr hage⟩
      have hleft (p : Site × ℕ) (hp : p ∈ H) : decode t.r (encode t.r p) = p := by
        obtain ⟨_,b,_,hloc,_⟩ := hold p hp
        refine Prod.ext ?_ ?_
        · change corner t.r (cell t.r p.1) = p.1
          calc
            _ = corner t.r (ω.2 b).val :=
              congrArg (corner t.r) (hloc ▸ location_cell t.size.positive ω b)
            _ = _ := hloc.symm
        · rfl
      have hinj : Set.InjOn (encode t.r) H :=
        fun p hp q hq he => (hleft p hp).symm.trans ((congrArg (decode t.r) he).trans (hleft q hq))
      have hback (S : Finset (Site × ℕ)) (hS : S ⊆ H) :
          (S.image (encode t.r)).image (decode t.r) = S := by
        rw [image_image]
        ext p
        simp only [mem_image, Function.comp_apply]
        constructor
        · rintro ⟨q,hq,he⟩
          rw [hleft q (hS hq)] at he
          exact he ▸ hq
        · intro hp
          exact ⟨p,hp,hleft p (hS hp)⟩
      refine sum_le_sum_of_injOn (fun S => S.image (encode t.r)) ?_ ?_ ?_ ?_
      · intro S hS T hT he
        have hs := mem_powerset.mp (mem_erase.mp hS).2
        have ht := mem_powerset.mp (mem_erase.mp hT).2
        exact (hback S hs).symm.trans ((congrArg (fun V => V.image (decode t.r)) he).trans (hback T ht))
      · intro V hV
        obtain ⟨S,hS,rfl⟩ := mem_image.mp hV
        obtain ⟨hne,hs⟩ := mem_erase.mp hS
        exact mem_erase.mpr ⟨(image_eq_empty.not.mpr hne),mem_powerset.mpr
          (fun p hp => by obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact hin_h q (mem_powerset.mp hs hq))⟩
      · intro S hS
        have hs := mem_powerset.mp (mem_erase.mp hS).2
        have he : (ω,z) ∈ t.debitEvent U i x (S.image (encode t.r)) := by
          refine ⟨⟨a,hact,rfl⟩,fun p hp => ?_⟩
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
          obtain ⟨_,b,hb,hloc,hz⟩ := hold q (hs hq)
          exact ⟨b,hb,by rw [encode, hloc, location_cell t.size.positive],hz.symm⟩
        rw [debitTest, Set.indicator_of_mem he, prod_image (hinj.mono hs)]
        apply le_of_eq
        refine prod_congr rfl fun p hp => ?_
        rw [← t.cellFactor_image, hback S hs, hleft p (hs hp)]
      · exact fun S _ _ => t.debitTest_nonneg K U i x S (ω,z)
    · rw [debit, ite_eq_right hact]
      exact mul_nonneg (by norm_num) (sum_nonneg fun S _ => t.debitTest_nonneg K U i _ S (ω,z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
