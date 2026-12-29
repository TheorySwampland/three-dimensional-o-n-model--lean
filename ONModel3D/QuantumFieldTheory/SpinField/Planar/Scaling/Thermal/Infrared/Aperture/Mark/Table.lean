module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Three
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Isolation

/-! The ordinary and marked tables use the same row-temperature
bridge law and the same magnetic normalizer. An unrestricted
time mark equals half a four-spin insertion in the original box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Record.Contact (Annulus Leg Table Nearby around clock unit window)
open scoped ENNReal Classical
variable {b : Band} {N i j k : ℕ} {V : Annulus} {x y z : Site}
    {K C A U c η H ε : ℝ}

variable (τ : Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N

theorem unit_pos (j : ℕ) : 0 < unit ν j := by
  have hc : 0 < ((box (2^j)).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  have ha : 0 < Threshold.axial ν (2^j) := free_axial_pos (in_band τ.property).1 (2^j)
  rw [unit,window,Finset.card_product,Nat.cast_mul]
  positivity

def ordinary (N j : ℕ) : Table N where
  value u := ENNReal.ofReal (unit ν j) * Record.Contact.weight (in_band τ.property).1.le j u
  finite := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Record.Contact.weight_finite (in_band τ.property).1.le N j)

theorem ordinary_cost
    {f : Leg N → Leg N → ℕ} (hf : ∀ u v, f u v ≤ 1) :
    (ordinary τ N j).joint (ordinary τ N j) (fun u v => f u v = 1) = cost τ j f := by
  have he : (ordinary τ N j).jointRaw (ordinary τ N j) (fun u v => f u v = 1) =
      (ENNReal.ofReal (unit ν j))^2 * Record.Contact.pair (in_band τ.property).1.le j f := by
    simp only [Table.jointRaw,ordinary,Record.Contact.pair,← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => tsum_congr fun v => ?_
    have hh := hf u v
    rcases (show f u v = 0 ∨ f u v = 1 by omega) with h | h
    · simp [h]
    simp only [h,ite_true,Nat.cast_one,one_mul]
    rw [sq,mul_mul_mul_comm]
  rw [Table.joint,he,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (unit_pos τ j).le,cost,Record.Contact.mean,unit,g]
  rw [show Critical.Drop.axial ν (2^j) = Threshold.axial ν (2^j) by rfl]
  simp only [div_eq_mul_inv,mul_inv,inv_pow,mul_pow]
  ring

def markedWord (N : ℕ) (e : Site × Site) (x : Site)
    (w : List ↥(box N)) : ℝ≥0∞ :=
  if h : e.1 ∈ box N ∧ e.2 ∈ box N ∧ x ∈ box N then
    Marked.read (freeGraph (in_band τ.property).1.le (box N)) 1 ⟨e.1,h.1⟩ ⟨e.2,h.2.1⟩
      (fun r => ENNReal.ofReal (1 - r ⟨x,h.2.2⟩)) w
  else 0

def insertion (N : ℕ) (e : Site × Site) (x : Site) :=
  if e.1 ∈ box N ∧ e.2 ∈ box N ∧ x ∈ box N then
    fourPoint (XY.freeLaw τ (box N)) e.1 e.2 x x / 2 else 0

theorem marked_total (N : ℕ) (e : Site × Site) (x : Site) :
    (∑' w, markedWord τ N e x w) = ENNReal.ofReal (insertion τ N e x) := by
  by_cases h : e.1 ∈ box N ∧ e.2 ∈ box N ∧ x ∈ box N
  · let a : ↥(box N) := ⟨e.1,h.1⟩
    let b : ↥(box N) := ⟨e.2,h.2.1⟩
    let y : ↥(box N) := ⟨x,h.2.2⟩
    have hp := Marked.first (freeGraph (in_band τ.property).1.le (box N)) zero_le_one le_rfl a b
      (Y := {y}) (fun _ _ => rfl) one_pos
    simp only [Marked.unitTime,Marked.stay,Finset.sum_singleton,div_one,pairResponse_eq,
      Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul,sq,freeGraph_fourPoint] at hp
    simp only [markedWord,insertion,dite_eq_left h,ite_eq_left h]
    exact hp
  simp [markedWord,insertion,h]

theorem insertion_nonneg (N : ℕ) (e : Site × Site) (x : Site) :
    0 ≤ insertion τ N e x := by
  unfold insertion
  split
  · rename_i h
    apply div_nonneg _ zero_le_two
    exact (XY.fourier_nonneg _ (freeGraph (in_band τ.property).1.le (box N)).nonneg _).trans_eq
      (freeGraph_fourPoint (in_band τ.property).1.le (box N) ⟨e.1,h.1⟩ ⟨e.2,h.2.1⟩
        ⟨x,h.2.2⟩ ⟨x,h.2.2⟩)
  exact le_rfl

def marked (N j : ℕ) (x : Site) : Table N where
  value u := if u.1 ∈ window j then
    ENNReal.ofReal (unit ν j) * markedWord τ N u.1 x u.2 else 0
  finite := by
    rw [tsum_prod',tsum_eq_sum (s := window j)]
    · apply ENNReal.sum_ne_top.mpr
      intro e he
      simp only [ite_eq_left he,ENNReal.tsum_mul_left,marked_total]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · intro e he
      simp [he]

theorem marked_read (x : Site)
    {E : Finset (Site × Site)} (he : E ⊆ window j) :
    (marked τ N j x).read (fun u => u.1 ∈ E) =
      unit ν j * ∑ e ∈ E, insertion τ N e x := by
  unfold Table.read Table.raw
  rw [tsum_prod',tsum_eq_sum (s := E)]
  · have heq : (∑ e ∈ E, ∑' w, @ite ℝ≥0∞ (e ∈ E) (Classical.propDecidable _) ((marked τ N j x).value (e,w)) 0) =
        ENNReal.ofReal (unit ν j) * ∑ e ∈ E, ENNReal.ofReal (insertion τ N e x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e h => ?_
      simp only [marked,ite_eq_left h,ite_eq_left (he h),ENNReal.tsum_mul_left,marked_total]
    refine (congrArg ENNReal.toReal heq).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => insertion_nonneg ..),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (unit_pos τ j).le,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => insertion_nonneg ..)]
  · intro e h
    simp [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
