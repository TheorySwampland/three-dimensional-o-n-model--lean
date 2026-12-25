module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Positive

/-! The reflection Cauchy inequality for differences of two sources,
summable/laplacian.md (2), (3), and the passage from finite families of
points to finitely supported sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive hankelDiff)

variable {K : Site → ℝ} {v : Side} {m n : ℕ} {f g : Site →₀ ℝ}

/-- Every site of the source has level at least `m`. -/
def Above (v : Side) (m : ℕ) (f : Site →₀ ℝ) : Prop := ∀ x ∈ f.support, (m:ℤ) ≤ v.level x

theorem Above.single {x : Site} (h : (m:ℤ) ≤ v.level x) (a : ℝ) : Above v m (.single x a) := by
  classical
  intro y hy
  rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]

theorem Above.add (hf : Above v m f) (hg : Above v m g) : Above v m (f+g) := by
  classical
  intro x hx
  rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
  · exact hf x h
  · exact hg x h

theorem Above.smul (hf : Above v m f) (a : ℝ) : Above v m (a • f) :=
  fun x hx => hf x (Finsupp.support_smul hx)

theorem Above.sum {I : Type*} {s : Finset I} {F : I → Site →₀ ℝ} (h : ∀ i ∈ s, Above v m (F i)) :
    Above v m (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x hx; simp at hx
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Reflection positivity of the form at all depths. -/
def Positive (m : ℕ) (K : Site → ℝ) (v : Side) : Prop :=
  ∀ f, Above v m f → ∀ n, 0 ≤ form K v n f f

theorem form_sum {I J : Type*} (s : Finset I) (t : Finset J) (F : I → Site →₀ ℝ)
    (H : J → Site →₀ ℝ) : form K v n (∑ i ∈ s, F i) (∑ j ∈ t, H j) =
      ∑ i ∈ s, ∑ j ∈ t, form K v n (F i) (H j) := by
  simp only [map_sum,LinearMap.sum_apply]
  exact Finset.sum_comm

/-- The translate of a source along the normal. -/
def lift (v : Side) (d : ℕ) : (Site →₀ ℝ) →ₗ[ℝ] (Site →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ fun x => x + d • v.normal

theorem form_lift (d e : ℕ) (f g : Site →₀ ℝ) :
    form K v n (lift v d f) (lift v e g) = form K v (n+d+e) f g := by
  have h : (form K v n).compl₁₂ (lift v d) (lift v e) = form K v (n+d+e) := by
    ext x y
    simp only [LinearMap.compl₁₂_apply,LinearMap.coe_comp,Function.comp_apply,
      Finsupp.lsingle_apply,lift,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,form_single,
      one_mul,v.meet_eq,v.turn_add]
    congr 1
    have ht (k : ℕ) : v.turn (k • v.normal) = k • v.normal := by
      induction k with
      | zero => cases v <;> ext k <;> fin_cases k <;> simp [Side.turn]
      | succ k ih => rw [succ_nsmul,v.turn_add,ih,v.turn_normal]
    rw [ht]
    simp only [add_smul]
    abel
  exact LinearMap.congr_fun₂ h f g

theorem Above.lift (hf : Above v m f) (d : ℕ) : Above v m (lift v d f) := by
  classical
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  have h := hf y hy
  cases v <;> simp [Side.level,Side.normal] at h ⊢ <;> omega

/-- The form of one source is a Hankel sequence. -/
theorem Positive.hankel (h : Positive m K v) (hf : Above v m f) :
    HankelPositive fun n => form K v n f f := by
  intro I _ d c n
  have hp := h (∑ i, c i • Energy.lift v (d i) f) (Above.sum fun i _ => (hf.lift _).smul _) n
  rw [form_sum] at hp
  refine hp.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  simp only [map_smul,LinearMap.smul_apply,form_lift,smul_eq_mul]
  ring

theorem form_bounded {C : ℝ} (hK : ∀ x, |K x| ≤ C) (f g : Site →₀ ℝ) :
    ∃ B : ℝ, ∀ n, |form K v n f g| ≤ B := by
  refine ⟨f.sum fun _ a => g.sum fun _ b => |a| * (|b| * C),fun n => ?_⟩
  rw [form_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)) (abs_nonneg _)

theorem Positive.diff_nonneg (h : Positive m K v) {C : ℝ} (hK : ∀ x, |K x| ≤ C)
    (hf : Above v m f) (k n : ℕ) : 0 ≤ diff k (fun n => form K v n f f) n :=
  (h.hankel hf).completeMonotone (form_bounded hK f f) k n

theorem form_symm (hs : ∀ x, K (v.turn x) = K x) (f g : Site →₀ ℝ) :
    form K v n f g = form K v n g f := by
  have h : form K v n = (form K v n).flip := by
    ext x y
    simp only [LinearMap.coe_comp,Function.comp_apply,Finsupp.lsingle_apply,LinearMap.flip_apply,
      form_single,one_mul,v.meet_eq]
    rw [← hs (x + v.turn y + n • v.normal)]
    have ht (k : ℕ) : v.turn (k • v.normal) = k • v.normal := by
      induction k with
      | zero => cases v <;> ext k <;> fin_cases k <;> simp [Side.turn]
      | succ k ih => rw [succ_nsmul,v.turn_add,ih,v.turn_normal]
    simp only [v.turn_add,v.turn_turn,ht]
    congr 1
    abel
  exact LinearMap.congr_fun₂ h f g

/-- Cauchy's inequality for the differenced form of two sources. -/
theorem Positive.pair (h : Positive m K v) {C : ℝ} (hK : ∀ x, |K x| ≤ C)
    (hs : ∀ x, K (v.turn x) = K x) (hf : Above v m f) (hg : Above v m g) (d k n : ℕ) :
    ((d:ℝ)+1)^k * |diff k (fun n => form K v n f g) (n+k*d)| ≤
      Real.sqrt (form K v n f f * form K v n g g) := by
  set a := fun n => form K v n f f
  set b := fun n => form K v n f g
  set c := fun n => form K v n g g
  have hq (p : ℝ) (j : ℕ) : 0 ≤ diff k a j * (p * p) + (2 * diff k b j) * p + diff k c j := by
    have h0 := h.diff_nonneg hK ((hf.smul p).add hg) k j
    have he : (fun n => form K v n (p • f + g) (p • f + g)) =
        fun n => (p*p) * a n + (2*p) * b n + 1 * c n := by
      funext i
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,a,b,c]
      rw [form_symm hs g f]
      ring
    rw [he,diff_combine] at h0
    linarith
  have hd := discrim_le_zero (fun p => hq p (n+k*d))
  rw [discrim] at hd
  have ha := diff_decay (h.diff_nonneg hK hf) d k n
  have hc := diff_decay (h.diff_nonneg hK hg) d k n
  have ha0 := h.diff_nonneg hK hf k (n+k*d)
  have hc0 := h.diff_nonneg hK hg k (n+k*d)
  have hD : (0:ℝ) < ((d:ℝ)+1)^k := by positivity
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq_abs]
  calc (((d:ℝ)+1)^k)^2 * diff k b (n+k*d)^2
      ≤ (((d:ℝ)+1)^k)^2 * (diff k a (n+k*d) * diff k c (n+k*d)) := by
        gcongr
        linarith
    _ = (((d:ℝ)+1)^k * diff k a (n+k*d)) * (((d:ℝ)+1)^k * diff k c (n+k*d)) := by ring
    _ ≤ a n * c n := mul_le_mul ha hc (mul_nonneg hD.le hc0) ((mul_nonneg hD.le ha0).trans ha)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
