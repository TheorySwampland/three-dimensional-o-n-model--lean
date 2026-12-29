module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Occupation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Free

/-! Keep both exterior prefixes in the change of a hit to an
occupation. The measure, the inserted mark and the clock are
all taken at the same temperature. -/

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

open Record.Contact (word Admitted outer around_mem disk embed preserve Frame Detected Admissible)
variable {R : ℝ} {B : ℕ}

theorem hit_row (V : Annulus) (N i j : ℕ) (z : Site) (R : ℝ) (P : Set Site → Prop) :
    (ordinary τ N j).raw (fun u => Record.Contact.visit V.a V.A j (2^i) z u = 1 ∧ P (outer z R u)) =
      ENNReal.ofReal (unit ν j) * ∑ e ∈ ends V.a V.A j z, ∑' w : List ↥(box N),
        if (∃ a ∈ w, a.val - z ∈ box (2^i)) ∧ P (outer z R (e,w))
        then word (in_band τ.property).1.le N e w else 0 := by
  rw [Table.raw,tsum_prod',tsum_eq_sum (s := ends V.a V.A j z)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hm : e ∈ window j := (Finset.mem_filter.mp he).1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    by_cases hh : ∃ a ∈ w, a.val - z ∈ box (2^i) <;>
      simp only [Record.Contact.visit,he,true_and,hh,ite_true,ite_false,ordinary,Record.Contact.weight,hm] <;> simp [mul_ite]
  intro e he
  simp [Record.Contact.visit,he]

theorem mark_row (V : Annulus) (N j : ℕ) (x z : Site) (R : ℝ) (P : Set Site → Prop) :
    (marked τ N j x).raw (fun u => Admitted V j z u ∧ P (outer z R u)) =
      ENNReal.ofReal (unit ν j) * ∑ e ∈ ends V.a V.A j z, ∑' w : List ↥(box N),
        if P (outer z R (e,w)) then markedWord τ N e x w else 0 := by
  rw [Table.raw,tsum_prod',tsum_eq_sum (s := ends V.a V.A j z)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hm : e ∈ window j := (Finset.mem_filter.mp he).1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    simp [Admitted,he,marked,hm,mul_ite]
  intro e he
  simp [Admitted,he]
theorem endpoint (hB : 10 ≤ B) (hh : Clock.WeakHit τ B K N i z)
    (hr : around z (B * 2^i) ⊆ box N) (hy : around z (10 * 2^i) ⊆ box N)
    {e : Site × Site} (ha : e.1 ∈ box N) (hb : e.2 ∈ box N)
    (he : B * (2:ℝ)^i < ‖e.1-z‖) (hf : B * (2:ℝ)^i < ‖e.2-z‖)
    (P : Set Site → Prop) :
    ENNReal.ofReal (clock ν i) * (∑' w : List ↥(box N), if (∃ a ∈ w, a.val - z ∈ box (2^i)) ∧
        P (outer z (B * (2:ℝ)^i) (e,w)) then word (in_band τ.property).1.le N e w else 0) ≤
      ENNReal.ofReal K * ∑ x ∈ around z (10 * 2^i), ∑' w,
        if P (outer z (B * (2:ℝ)^i) (e,w)) then markedWord τ N e x w else 0 := by
  let a : ↥(box N) := ⟨e.1,ha⟩
  let b : ↥(box N) := ⟨e.2,hb⟩
  have ha' : ¬ disk N z (B * (2:ℝ)^i) a := by simpa only [disk,a,dist_eq_norm,not_le] using he
  have hb' : ¬ disk N z (B * (2:ℝ)^i) b := by simpa only [disk,b,dist_eq_norm,not_le] using hf
  have h := preserve _ (hh hr hy) (Record.Contact.marks_inside hB hy) (fun _ h => Record.Contact.disk_of_mem hB h)
    ha' hb' (Record.Contact.seen _ _ e P)
  simp only [word,dite_eq_left (And.intro ha hb)]
  refine le_trans (le_of_eq (congrArg (ENNReal.ofReal (clock ν i) * ·) ?_))
    (h.trans_eq (congrArg (ENNReal.ofReal K * ·) ?_))
  · refine tsum_congr fun w => ?_
    by_cases hx : (∃ a ∈ w, a.val-z ∈ box (2^i)) ∧ P (outer z (B*(2:ℝ)^i) (e,w))
    · rw [ite_eq_left hx,ite_eq_left hx]
    rw [ite_eq_right hx,ite_eq_right hx]
  rw [← Finset.sum_attach (around z (10*2^i))]
  rw [Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun x _ => tsum_congr fun w => ?_
  simp only [markedWord,dite_eq_left (show e.1 ∈ box N ∧ e.2 ∈ box N ∧ x.val ∈ box N from
    ⟨ha,hb,hy x.property⟩)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
