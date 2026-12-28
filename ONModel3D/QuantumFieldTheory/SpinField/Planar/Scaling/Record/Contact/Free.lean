module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Replay

/-! Ordinary bridges on a weakened finite free box. Only the
squared site radii outside the protected cube are allowed to vary.
The two ends are accessible from its exterior in a single jump. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Threshold Bridge
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

variable {N i j B : ℕ} {z : Site} {ν : State} {V : Annulus} {K : ℝ}

@[expose] def embed {t : ℕ} (h : around z t ⊆ box N)
    (x : ↥(around z t)) : ↥(box N) := ⟨x.val,h x.property⟩

@[expose] def WeakHit (ν : State) (B : ℕ) (K : ℝ) (N i : ℕ) (z : Site) : Prop :=
  around z (B * 2^i) ⊆ box N → ∀ h : around z (10 * 2^i) ⊆ box N,
    Hitting (freeGraph betaChi_pos.le (box N)) (disk N z (B * (2:ℝ)^i))
      (fun a => a.val - z ∈ box (2^i)) (embed h)
      (ENNReal.ofReal (clock ν i)) (ENNReal.ofReal K)

/-- Comparison of a hit with the integrated holding time in a tenfold
cube, for each fixed radius in large enough free volumes. -/
@[expose] def TimeBound (ν : State) (B : ℕ) (K : ℝ) : Prop :=
  ∀ i, ∀ᶠ N in atTop, ∀ z, WeakHit ν B K N i z

private theorem seen (z : Site) (R : ℝ) (e : Site × Site) (P : Set Site → Prop) :
    External (disk N z R) (fun w => P (outer z R (e,w))) :=
  fun p q => ⟨P (exposed p q),fun w hw => by simp only [outer_splice z R e hw]⟩

private theorem disk_of_mem {a : ↥(box N)} (hB : 10 ≤ B) (h : a.val - z ∈ box (2^i)) :
    disk N z (B * (2:ℝ)^i) a := by
  rw [disk,dist_eq_norm]
  have hh := Critical.mem_box_norm.mp h
  rw [Nat.cast_pow,Nat.cast_two] at hh
  exact hh.trans (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (by omega)))

private theorem marks_inside (hB : 10 ≤ B) (hy : around z (10 * 2^i) ⊆ box N)
    (x : ↥(around z (10*2^i))) : disk N z (B * (2:ℝ)^i) (embed hy x) := by
  rw [disk,dist_eq_norm]
  have hh := around_mem.mp x.property
  push_cast at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity))

theorem endpoint (hB : 10 ≤ B) (hh : WeakHit ν B K N i z)
    (hr : around z (B * 2^i) ⊆ box N) (hy : around z (10 * 2^i) ⊆ box N)
    {e : Site × Site} (ha : e.1 ∈ box N) (hb : e.2 ∈ box N)
    (he : B * (2:ℝ)^i < ‖e.1-z‖) (hf : B * (2:ℝ)^i < ‖e.2-z‖)
    (P : Set Site → Prop) :
    ENNReal.ofReal (clock ν i) * (∑' w : List ↥(box N), if (∃ a ∈ w, a.val - z ∈ box (2^i)) ∧
        P (outer z (B * (2:ℝ)^i) (e,w)) then word betaChi_pos.le N e w else 0) ≤
      ENNReal.ofReal K * ∑ x ∈ around z (10 * 2^i), ∑' w,
        if P (outer z (B * (2:ℝ)^i) (e,w)) then markedWord N e x w else 0 := by
  let a : ↥(box N) := ⟨e.1,ha⟩
  let b : ↥(box N) := ⟨e.2,hb⟩
  have ha' : ¬ disk N z (B * (2:ℝ)^i) a := by simpa only [disk,a,dist_eq_norm,not_le] using he
  have hb' : ¬ disk N z (B * (2:ℝ)^i) b := by simpa only [disk,b,dist_eq_norm,not_le] using hf
  have h := preserve _ (hh hr hy) (marks_inside hB hy) (fun _ h => disk_of_mem hB h)
    ha' hb' (seen _ _ e P)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
