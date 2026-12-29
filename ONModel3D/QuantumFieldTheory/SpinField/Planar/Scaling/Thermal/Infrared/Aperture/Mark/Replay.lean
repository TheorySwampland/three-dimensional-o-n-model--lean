module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Endpoint

/-! Apply the single-word estimate first with the other bridge
held fixed and then with one marked prefix fixed. Radius and
volume thresholds may depend on each temperature. -/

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

open Record.Contact (word Admitted outer around_mem disk embed preserve Frame Detected Admissible)
variable {R : ℝ} {B : ℕ}

def Replay (V : Annulus) (K : ℝ) (N i j : ℕ) (z : Site) (R : ℝ) : Prop :=
  ∀ P : Set Site → Prop,
    clock ν i * (ordinary τ N j).read
      (fun u => Record.Contact.visit V.a V.A j (2^i) z u = 1 ∧ P (outer z R u)) ≤
    K * ∑ x ∈ around z (10*2^i),
      (marked τ N j x).read (fun u => Admitted V j z u ∧ P (outer z R u))

theorem replay_twice (hK : 0 ≤ K)
    (h : Replay τ V K N i j z R) (s δ : ℕ) :
    clock ν i ^ 2 *
      (ordinary τ N j).joint (ordinary τ N j) (Detected V j (2^i) s δ R z) ≤
    K^2 * ∑ x ∈ around z (10*2^i), ∑ y ∈ around z (10*2^i),
      (marked τ N j x).joint (marked τ N j y) (Admissible V j s δ R z) := by
  let W := ordinary τ N j
  let M := marked τ N j
  let Z := around z (10*2^i)
  let F := Detected V j (2^i) s δ R z (N := N)
  let G (u v : Leg N) := Record.Contact.visit V.a V.A j (2^i) z u = 1 ∧ Admitted V j z v ∧
    Frame z s δ (outer z R u) (outer z R v)
  let H := Admissible V j s δ R z (N := N)
  have hp := (Clock.clock_pos τ i).le
  have h₁ : clock ν i * W.joint W F ≤ K * ∑ y ∈ Z, W.joint (M y) G := by
    apply Table.replace W W M F (fun _ => G) hp hK
    intro u
    change clock ν i * W.read (fun v => Record.Contact.visit V.a V.A j (2^i) z u = 1 ∧
      Record.Contact.visit V.a V.A j (2^i) z v = 1 ∧ Frame z s δ (outer z R u) (outer z R v)) ≤ _
    simpa only [G,W,Z,M,and_left_comm] using
      h (fun Y => Record.Contact.visit V.a V.A j (2^i) z u = 1 ∧ Frame z s δ (outer z R u) Y)
  have h₂ (y : Site) : clock ν i * W.joint (M y) G ≤
      K * ∑ x ∈ Z, (M x).joint (M y) H := by
    rw [Table.swap W (M y)]
    simp_rw [Table.swap (M _) (M y) H]
    apply Table.replace (M y) W M (fun v u => G u v) (fun _ v u => H u v) hp hK
    intro v
    exact h (fun X => Admitted V j z v ∧ Frame z s δ X (outer z R v))
  calc
    _ ≤ clock ν i * (K * ∑ y ∈ Z, W.joint (M y) G) := by
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ hp
    _ = K * ∑ y ∈ Z, clock ν i * W.joint (M y) G := by rw [mul_left_comm,← Finset.mul_sum]
    _ ≤ K * ∑ y ∈ Z, K * ∑ x ∈ Z, (M x).joint (M y) H :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h₂ y) hK
    _ = _ := by rw [← Finset.mul_sum,← mul_assoc,← sq,Finset.sum_comm]

theorem replay_of_weak (hB : 10 ≤ B) (hK : 0 ≤ K)
    (h : Clock.WeakHit τ B K N i z) (hs : B * (2:ℝ)^i < V.a * 2^j)
    (hv : ∀ e ∈ ends V.a V.A j z, e.1 ∈ box N ∧ e.2 ∈ box N ∧
      ∀ x ∈ box (B*2^i), z+x ∈ box N) :
    Replay τ V K N i j z (B * (2:ℝ)^i) := by
  intro P
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hK (Finset.sum_nonneg fun _ _ => Table.read_nonneg ..))).mp
  rw [Table.read_scale _ _ (Clock.clock_pos τ i).le,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => mul_nonneg hK (Table.read_nonneg ..))]
  simp_rw [Table.read_scale _ _ hK,mark_row]
  rw [hit_row,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
  rw [mul_left_comm (ENNReal.ofReal (clock ν i)),mul_left_comm (ENNReal.ofReal K)]
  apply mul_le_mul_right
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨ha,hb,ht⟩ := hv e he
  have hr : around z (B*2^i) ⊆ box N := by
    intro x hx
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hx
    exact ht a ha'
  have hy : around z (10*2^i) ⊆ box N := by
    intro x hx
    exact hr (around_mem.mpr ((around_mem.mp hx).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hB))))
  obtain ⟨_,hs₁,hs₂⟩ := Finset.mem_filter.mp he
  exact endpoint τ hB h hr hy ha hb (hs.trans_le hs₁.1) (hs.trans_le hs₂.1) P


theorem retain (hK : 0 ≤ K) (h : Clock.Bound K) (hm : 20 ≤ V.a * 2^V.L)
    (hij : i + V.L ≤ j) (hw : (2:ℝ)^j * m τ ≤ 1) :
    ∀ᶠ N in atTop, ∀ z, Replay τ V K N i j z (11 * (2:ℝ)^i) := by
  have ha := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  have hs : 11 * (2:ℝ)^i < V.a * 2^j := by
    refine (mul_lt_mul_of_pos_right ((by norm_num : (11:ℝ)<20).trans_le hm)
      (by positivity : 0 < (2:ℝ)^i)).trans_le ?_
    rw [mul_assoc,← pow_add,add_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hij) ha.le
  have hi := dyadic_mono (in_band τ.property) (show i ≤ j by omega) hw
  filter_upwards [h τ i hi,Arrival.room V.a V.A j (11*2^i)] with N hn hh z
  exact replay_of_weak τ (by decide : 10 ≤ 11) hK (hn z) (by simpa using hs) (hh z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
