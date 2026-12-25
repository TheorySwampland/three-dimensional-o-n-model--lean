module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Calm

/-! A potential is cut into finitely many pieces in small balls, item 4 of the survey. This
covers all points which on some axis differ from the points of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L m : ℕ} {φ ψ : Space → ℝ} {K : Fin m → Bool × Bool} {p : Fin m → Space} {ε : ℝ} {u : Space}

theorem mean_against (W : List Atom) (R : ℕ) :
    mean i j ν R W = against i j ν R (fun _ => 1) W := by
  simp only [mean,against,one_mul]

theorem mean_sample_add (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (s : Bool) (R : ℕ)
    (W : List Atom) :
    mean i j ν R ((Piece.wave s L (laplacian fun x => φ x + ψ x)).atom R :: W) =
      mean i j ν R ((Piece.wave s L (laplacian φ)).atom R :: W) +
        mean i j ν R ((Piece.wave s L (laplacian ψ)).atom R :: W) := by
  have h (x : Space) : laplacian (fun x => φ x + ψ x) x = laplacian φ x + laplacian ψ x := by
    simpa using Tensor.laplacian_add_mul hφ hψ 1 x
  have h1 : sample R L (laplacian fun x => φ x + ψ x) =
      sample R L (laplacian φ) + sample R L (laplacian ψ) := by
    ext x
    simp only [Finsupp.add_apply,sample_apply,h]
    split_ifs
    · rw [add_div]
    · rw [add_zero]
  simp only [Piece.atom,h1,mean_against]
  exact against_add continuous_const s _ _ W

theorem Calm.add (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (h : Calm i j ν L K p φ)
    (h' : Calm i j ν L K p ψ) : Calm i j ν L K p fun x => φ x + ψ x := by
  intro η hη
  filter_upwards [h (η / 2) (by positivity),h' (η / 2) (by positivity)] with z h1 h2 s x hx
  rw [mean_sample_add hφ hψ]
  linarith [abs_add_le (mean i j ν z.1 ((Piece.wave s L (laplacian φ)).atom z.1 :: row K x))
    (mean i j ν z.1 ((Piece.wave s L (laplacian ψ)).atom z.1 :: row K x)),h1 s x hx,h2 s x hx]

theorem calm_zero (h : ∀ x, φ x = 0) : Calm i j ν L K p φ := by
  intro η hη
  refine Eventually.of_forall fun z s x _ => ?_
  have h1 : φ = fun _ => 0 := funext h
  have h2 : sample z.1 L (laplacian φ) = 0 := by
    ext x
    rw [sample_apply,h1,laplacian_const]
    simp
  rw [Piece.atom,h2,mean_against,against_sum continuous_const,Finsupp.sum_zero_index,abs_zero]
  exact hη.le

/-- The part of a potential in a ball around `u`. -/
def core (ε : ℝ) (u : Space) (φ : Space → ℝ) (x : Space) : ℝ := φ x * cap ε (x - u)

/-- The part of a potential outside a ball around `u`. -/
def rest (ε : ℝ) (u : Space) (φ : Space → ℝ) (x : Space) : ℝ := φ x * (1 - cap ε (x - u))

theorem contDiff_cap_sub (ε : ℝ) (u : Space) : ContDiff ℝ 2 fun x => cap ε (x - u) :=
  (contDiff_cap ε).comp (contDiff_id.sub contDiff_const)

theorem contDiff_core (hφ : ContDiff ℝ 2 φ) (ε : ℝ) (u : Space) : ContDiff ℝ 2 (core ε u φ) :=
  hφ.mul (contDiff_cap_sub ε u)

theorem contDiff_rest (hφ : ContDiff ℝ 2 φ) (ε : ℝ) (u : Space) : ContDiff ℝ 2 (rest ε u φ) :=
  hφ.mul (contDiff_const.sub (contDiff_cap_sub ε u))

theorem core_add_rest (ε : ℝ) (u : Space) (φ : Space → ℝ) :
    (fun x => core ε u φ x + rest ε u φ x) = φ := by
  funext x
  simp only [core,rest]
  ring

theorem core_region (hε : 0 < ε) :
    tsupport (core ε u φ) ⊆ tsupport φ ∩ closedBall u (3 / 2 * ε) := by
  refine closure_minimal (fun x hx => ⟨subset_closure fun h => hx ?_,?_⟩)
    ((isClosed_tsupport φ).inter isClosed_closedBall)
  · simp only [core,h,zero_mul]
  · by_contra h
    rw [mem_closedBall,dist_eq_norm,not_le] at h
    exact hx (by simp only [core,cap_zero hε h.le,mul_zero])

theorem rest_region (hε : 0 < ε) :
    tsupport (rest ε u φ) ⊆ tsupport φ ∩ (ball u ε)ᶜ := by
  refine closure_minimal (fun x hx => ⟨subset_closure fun h => hx ?_,fun h => hx ?_⟩)
    ((isClosed_tsupport φ).inter isOpen_ball.isClosed_compl)
  · simp only [rest,h,zero_mul]
  · rw [mem_ball,dist_eq_norm] at h
    simp only [rest,cap_one hε h.le,sub_self,mul_zero]

/-- A ball around `u` which on some axis is far from the points of the word. -/
def Loose (p : Fin m → Space) (u : Space) (r : ℝ) : Prop :=
  0 < r ∧ (∃ a : Fin 3, ∀ l, 4 * r ≤ |p l a - u a|) ∧ ∀ l l', l ≠ l' → 4 * r ≤ ‖p l - p l'‖

/-- A positive lower bound of finitely many positive numbers. -/
theorem exists_lower {ι : Type*} [Finite ι] (f : ι → ℝ) (P : ι → Prop) (h : ∀ k, P k → 0 < f k) :
    ∃ r : ℝ, 0 < r ∧ ∀ k, P k → r ≤ f k := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨r,hr,h1⟩ : ∃ r : ℝ, 0 < r ∧ ∀ k ∈ (Finset.univ : Finset ι), P k → r ≤ f k := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | insert k S _ ih =>
      obtain ⟨r,hr,h1⟩ := ih
      by_cases hk : P k
      · refine ⟨min r (f k),lt_min hr (h k hk),fun l hl hPl => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h1 l hl hPl)
      · refine ⟨r,hr,fun l hl hPl => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact absurd hPl hk
        · exact h1 l hl hPl
  exact ⟨r,hr,fun k => h1 k (Finset.mem_univ k)⟩

theorem exists_separation (hp : Function.Injective p) :
    ∃ r : ℝ, 0 < r ∧ ∀ l l', l ≠ l' → 4 * r ≤ ‖p l - p l'‖ := by
  obtain ⟨r,hr,h1⟩ := exists_lower (fun k : Fin m × Fin m => ‖p k.1 - p k.2‖)
    (fun k => k.1 ≠ k.2) fun k hk => norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hk (hp h))
  exact ⟨r / 4,by positivity,fun l l' hl => by linarith [h1 (l,l') hl]⟩

theorem exists_loose (hp : Function.Injective p) {a : Fin 3} (hu : ∀ l, u a ≠ p l a) :
    ∃ r, Loose p u r := by
  obtain ⟨r,hr,h1⟩ := exists_separation hp
  obtain ⟨r',hr',h2⟩ := exists_lower (fun l => |p l a - u a|) (fun _ => True)
    fun l _ => abs_pos.mpr (sub_ne_zero.mpr (hu l).symm)
  refine ⟨min r (r' / 4),by positivity,⟨a,fun l => ?_⟩,fun l l' hl => ?_⟩
  · linarith [h2 l trivial,min_le_right r (r' / 4)]
  · linarith [h1 l l' hl,min_le_left r (r' / 4)]

theorem calm_cover (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hw : SlabWord i j ν)
    (hK : Tensor.IsNewtonian i j ν fun n => n) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hL : 1 ≤ L) (hs : tsupport φ ⊆ ball 0 L) (hp : Function.Injective p)
    (hu : ∀ u ∈ tsupport φ, ∃ a : Fin 3, ∀ l, u a ≠ p l a) : Calm i j ν L K p φ := by
  classical
  have h1 (u : Space) : ∃ r : ℝ, 0 < r ∧ (u ∈ tsupport φ → Loose p u r) := by
    by_cases h : u ∈ tsupport φ
    · obtain ⟨a,ha⟩ := hu u h
      obtain ⟨r,hr⟩ := exists_loose hp ha
      exact ⟨r,hr.1,fun _ => hr⟩
    · exact ⟨1,one_pos,fun h' => absurd h' h⟩
  choose r hr hg using h1
  obtain ⟨T,hT,hcov⟩ := hc.elim_nhds_subcover (fun u => ball u (r u / 2)) fun u _ =>
    ball_mem_nhds u (half_pos (hr u))
  have h2 : ∀ T : Finset Space, (∀ u ∈ T, Loose p u (r u)) → ∀ ψ : Space → ℝ, ContDiff ℝ 2 ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ ball 0 L → tsupport ψ ⊆ ⋃ u ∈ T, ball u (r u / 2) →
        Calm i j ν L K p ψ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ ψ _ _ _ h3
      refine calm_zero fun x => image_eq_zero_of_notMem_tsupport fun hx => ?_
      simpa using h3 hx
    | insert u T _ ih =>
      intro hT ψ hψ hψc hψs h3
      have h4 := hr u
      have h5 : 0 < r u / 2 := half_pos h4
      rw [← core_add_rest (r u / 2) u ψ]
      refine Calm.add (contDiff_core hψ _ _) (contDiff_rest hψ _ _) ?_ ?_
      · obtain ⟨_,⟨a,ha⟩,hs'⟩ := hT u (Finset.mem_insert_self u T)
        refine calm_near h hij hw hK (contDiff_core hψ _ _) hψc.mul_right hL
          (fun x hx => hψs (core_region h5 hx).1) h4 (fun x hx => ?_) ha hs'
        exact closedBall_subset_closedBall (by linarith) (core_region h5 hx).2
      · refine ih (fun v hv => hT v (Finset.mem_insert_of_mem hv)) _ (contDiff_rest hψ _ _)
          hψc.mul_right (fun x hx => hψs (rest_region h5 hx).1) fun x hx => ?_
        obtain ⟨h6,h7⟩ := rest_region h5 hx
        have h8 := h3 h6
        simp only [Finset.mem_insert,mem_iUnion,exists_prop] at h8 ⊢
        obtain ⟨v,rfl | hv,hxv⟩ := h8
        · exact absurd hxv h7
        · exact ⟨v,hv,hxv⟩
  exact h2 T (fun u hu => hg u (hT u hu)) φ hφ hc hs hcov

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
