module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Universal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Update

/-! Operator norm of the true reverse discrepancy, uniform on the
entire unit ball of a moving fine window. The extra discrete index
allows the detecting test to depend on the retained Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction

open Reference Reading Clipping Green Trajectory Asymptotics Filter
open scoped Classical

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {N R : ι → ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℕ → ℕ → ℝ}

theorem pull {T : ι → ℤ → Tower F} {κ : Type*} {u : κ → ι} {k : Filter κ}
    (h : Reports l a T w) (hu : Tendsto u k l) : Reports k (a ∘ u) (T ∘ u) w := by
  intro L hL n hn
  obtain ⟨d,hd,he⟩ := h L hL n hn
  exact ⟨d ∘ u,hd.pull hu,hu.eventually he⟩

theorem uniform_of_tests {Ω : ι → Type} [∀ s, Fintype (Ω s)]
    (φ : ℕ → ∀ s, (Ω s → ℝ) →L[ℝ] ℝ) {m : ℕ}
    (h : ∀ X : ∀ t : ι × ℕ, Ω t.1 → ℝ, (∀ t x, |X t x| ≤ 1) →
      ∀ᶠ n in atTop, (fun t => φ n t.1 (X t)) =O[comap Prod.fst l]
        fun t => a t.1 ^ m) :
    ∀ᶠ n in atTop, (fun s => ‖φ n s‖) =O[l] fun s => a s ^ m := by
  choose X hX he using fun n s => detect (φ n s)
  filter_upwards [h (fun t => X t.2 t.1) (fun _ => hX _ _)] with n hn
  have hv : Tendsto (fun s => (s,n)) l (comap Prod.fst l) := tendsto_comap_iff.mpr tendsto_id
  refine IsBigO.trans ?_ ((hn.comp_tendsto hv).norm_left.const_mul_left 2)
  apply IsBigO.of_norm_le
  intro s
  rw [norm_norm]
  exact he n s

variable {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A]
    {p q : ι → ℤ → Letters A} {b : ℕ} {K : Channel b A}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} {D : Reading.Tests A F} {C : ℝ}

theorem pointwise (P : ∀ s i, Sample B (p s i))
    (Q : ∀ s i, Sample D (q s i))
    (H : ∀ s i, (reports cubes Q p s i).Control (w 2) C)
    (ha : PositiveScale l a) (hr : Reports l a (reports cubes Q p) w)
    (i : Position l a)
    (hp : ∀ᶠ s in l, K.push (p s (i.val s-1)) = p s (i.val s) ∧
      K.push (q s (i.val s-1)) = q s (i.val s))
    (hq : ∀ᶠ s in l, K.push (p s (i.val s)) = p s (i.val s+1) ∧
      K.push (q s (i.val s)) = q s (i.val s+1))
    (h : ∀ s, K.support (cubes.box (N s)) ⊆ cubes.box (R s+1))
    (hw : ∀ k : ℕ, 2 ≤ k → ∃ D : ℕ, w k =O[atTop] (fun n => (n+1:ℝ)^D))
    {M : ℕ} (hR : (fun s => (R s:ℝ)) =O[l] fun s => window a s ^ M)
    (hN : Slow l a (fun s => (N s:ℝ)))
    (X : ∀ s, (↥(cubes.box (R s+1)) → A) → ℝ) (hX : ∀ s x, |X s x| ≤ 1) (m : ℕ) :
    ∀ᶠ n in atTop, (fun s =>
      defect (Q s (i.val s)) (h s) (p s (i.val s)) (n+1)
        (corrected (laws Q) H s (i.val s)) (corrected (laws Q) H s (i.val s+1)) (X s)) =O[l]
      fun s => a s ^ m := by
  simp only [defect_apply]
  exact update P Q H ha hr i hp hq h hw hR hN (X := X) (Eventually.of_forall hX) m

omit [Nonempty A] in
theorem pull_reports {κ : Type*} {u : κ → ι} {k : Filter κ} {J : Exhaustion}
    (Q : ∀ s i, Sample D (q s i)) (h : Reports l a (reports J Q p) w)
    (hu : Tendsto u k l) :
    Reports k (fun s => a (u s))
      (reports J (q := fun s => q (u s)) (fun s => Q (u s)) (fun s => p (u s))) w :=
  pull h hu

theorem uniform (P : ∀ s i, Sample B (p s i))
    (Q : ∀ s i, Sample D (q s i))
    (H : ∀ s i, (reports cubes Q p s i).Control (w 2) C)
    (ha : PositiveScale l a) (hr : Reports l a (reports cubes Q p) w)
    (i : Position l a)
    (hp : ∀ᶠ s in l, K.push (p s (i.val s-1)) = p s (i.val s) ∧
      K.push (q s (i.val s-1)) = q s (i.val s))
    (hq : ∀ᶠ s in l, K.push (p s (i.val s)) = p s (i.val s+1) ∧
      K.push (q s (i.val s)) = q s (i.val s+1))
    (h : ∀ s, K.support (cubes.box (N s)) ⊆ cubes.box (R s+1))
    (hw : ∀ k : ℕ, 2 ≤ k → ∃ D : ℕ, w k =O[atTop] (fun n => (n+1:ℝ)^D))
    {M : ℕ} (hR : (fun s => (R s:ℝ)) =O[l] fun s => window a s ^ M)
    (hN : Slow l a (fun s => (N s:ℝ))) (m : ℕ) :
    ∀ᶠ n in atTop, (fun s =>
      ‖defect (Q s (i.val s)) (h s) (p s (i.val s)) (n+1)
        (corrected (laws Q) H s (i.val s)) (corrected (laws Q) H s (i.val s+1))‖) =O[l]
      fun s => a s ^ m := by
  let φ (n : ℕ) (s : ι) := defect (Q s (i.val s)) (h s) (p s (i.val s)) (n+1)
    (corrected (laws Q) H s (i.val s)) (corrected (laws Q) H s (i.val s+1))
  refine uniform_of_tests (Ω := fun s => ↥(cubes.box (R s+1)) → A)
    (a := a) (m := m) φ ?_
  intro X hX
  let u : ι × ℕ → ι := Prod.fst
  let k := comap u l
  have hu : Tendsto u k l := tendsto_comap
  have ha' : PositiveScale k (a ∘ u) := ⟨hu.eventually ha.pos,ha.zero.comp hu⟩
  let j : Position k (a ∘ u) := ⟨i.val ∘ u,by
    obtain ⟨c,hc,ht⟩ := i.size
    exact ⟨c,hc,hu.eventually ht⟩⟩
  exact pointwise (p := fun s => p (u s)) (q := fun s => q (u s))
    (R := fun s => R (u s)) (N := fun s => N (u s)) (K := K) (w := w) (C := C)
    (fun s => P (u s)) (fun s => Q (u s)) (fun s => H (u s))
    ha' (pull_reports Q hr hu) j (hu.eventually hp) (hu.eventually hq) (fun s => h (u s))
    hw (hR.comp_tendsto hu) (fun ε hε => (hN ε hε).comp_tendsto hu)
    X hX m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction
