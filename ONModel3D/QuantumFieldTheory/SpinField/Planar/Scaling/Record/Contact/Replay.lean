module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Replace

/-! The one-bridge comparison with the two exterior prefixes
retained. Apply it twice, first fixing one complete word and then
fixing the new marked word. No old intersection is required to
survive in the replaced segments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Qualification
open IntegerCharge.Growth.History (State)

@[expose] noncomputable def clock (ν : State) (i : ℕ) : ℝ :=
  ((2:ℝ)^i)^3 * amplitude ν (2^i)

theorem clock_pos {ν : State} (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) :
    0 < clock ν i := mul_pos (by positivity) (amplitude_pos hν _)

/-- Prefix-restricted form of the hitting-time estimate for a single
bridge. The predicate can inspect the union of the two prefix ranges. -/
@[expose] def Replay (ν : State) (V : Annulus) (K : ℝ) (N i j : ℕ) (z : Site) (R : ℝ) : Prop :=
  ∀ P : Set Site → Prop,
    clock ν i * (ordinary ν N j).read
      (fun u => visit V.a V.A j (2^i) z u = 1 ∧ P (outer z R u)) ≤
    K * ∑ x ∈ around z (10*2^i),
      (marked ν N j x).read (fun u => Admitted V j z u ∧ P (outer z R u))

@[expose] def Admissible (V : Annulus) (j s δ : ℕ) (R : ℝ) (z : Site) {N : ℕ}
    (u v : Leg N) : Prop :=
  Admitted V j z u ∧ Admitted V j z v ∧ Frame z s δ (outer z R u) (outer z R v)

variable {ν : State} {V : Annulus} {N i j : ℕ} {z : Site} {R K : ℝ}

theorem replay_twice (hν : IsFreeBoundaryState betaChi ν) (hK : 0 ≤ K)
    (h : Replay ν V K N i j z R) (s δ : ℕ) :
    clock ν i ^ 2 *
      (ordinary ν N j).joint (ordinary ν N j) (Detected V j (2^i) s δ R z) ≤
    K^2 * ∑ x ∈ around z (10*2^i), ∑ y ∈ around z (10*2^i),
      (marked ν N j x).joint (marked ν N j y) (Admissible V j s δ R z) := by
  let W := ordinary ν N j
  let M := marked ν N j
  let Z := around z (10*2^i)
  let F := Detected V j (2^i) s δ R z (N := N)
  let G (u v : Leg N) := visit V.a V.A j (2^i) z u = 1 ∧ Admitted V j z v ∧
    Frame z s δ (outer z R u) (outer z R v)
  let H := Admissible V j s δ R z (N := N)
  have hp := (clock_pos hν i).le
  have h₁ : clock ν i * W.joint W F ≤ K * ∑ y ∈ Z, W.joint (M y) G := by
    apply Table.replace W W M F (fun _ => G) hp hK
    intro u
    change clock ν i * W.read (fun v => visit V.a V.A j (2^i) z u = 1 ∧
      visit V.a V.A j (2^i) z v = 1 ∧ Frame z s δ (outer z R u) (outer z R v)) ≤ _
    simpa only [G,W,Z,M,and_left_comm] using
      h (fun Y => visit V.a V.A j (2^i) z u = 1 ∧ Frame z s δ (outer z R u) Y)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
