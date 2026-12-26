module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Nested

/-! Loads and sparse cells in large free boxes. All bounds are moments of the time for one of countably many windows, so one condition on the boxes gives them for all windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge (freeGraph)
open Bridge.Chain.Marks (lag dose powerTime measurable_lag)
open Bridge.Chain.Lattice (Bump inside leg_nonneg mark_nonneg legUnit markUnit legUnit_pos markUnit_pos mark_time mark_time_on)
open Bridge.Chain.Local (cap cap_bump cap_one cap_continuous nears grain_sum grain_sum_on)
open Harmonic (Limit.Joint)
open Harmonic.Spatial (point)
open Qualification (amplitude amplitude_pos)
open Long.Profile (Selected)
open Height.Wave (Space)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Critical.Spacing → SpinConfiguration 2 → SpinField.Field 2} {η ρ ρ₁ : ℝ} {n m L : ℕ}
  {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {κ f φ : Space → ℝ} {a ψ : Point 2 → ℝ}


/-- A power of one clock between two local windows of a free box is a moment of the time. -/
theorem final_power (hν : IsFreeBoundaryState betaChi ν) {Λ : Finset Site} (o : ↥Λ) (n m : ℕ) (ha : ∀ X, 0 ≤ a X) (hψ : ∀ X, 0 ≤ ψ X)
    (hκ : ∀ x, 0 ≤ κ x) (hf : ∀ x, 0 ≤ f x)
    (h₁ : ∀ X, flatten κ X ≤ a X) (h₂ : ∀ X, flatten f X ≤ a X) (h₃ : ∀ X, flatten φ X ≤ ψ X) :
    final (medium hν n (full (crate Λ o)) (full_nonneg _)).graph ((medium hν n (full (crate Λ o)) (full_nonneg _)).spot κ) []
      ((medium hν n (full (crate Λ o)) (full_nonneg _)).raw f) (fun r => lag ((medium hν n (full (crate Λ o)) (full_nonneg _)).mark φ)
        (medium hν n (full (crate Λ o)) (full_nonneg _)).q r^m) (medium hν n (full (crate Λ o)) (full_nonneg _)).q ≤
      ENNReal.ofReal (powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (Lattice.leg ν n a)) (inside Λ (Lattice.mark ν n ψ)) 1 m) := by
  let N := medium hν n (full (crate Λ o)) (full_nonneg _)
  let g := freeGraph betaChi_pos.le Λ
  let w := inside Λ (Lattice.leg ν n a)
  let V := inside Λ (Lattice.mark ν n ψ)
  have hU := legUnit_pos hν n
  have hU' := markUnit_pos hν n
  have hA := Threshold.axial_pos hν (2^n)
  have hw : 0 ≤ w := fun x => div_nonneg (ha _) hU.le
  have hV : 0 ≤ V := fun x => div_nonneg (hψ _) hU'.le
  have hm : Measurable fun r : ↥Λ → ℝ => ENNReal.ofReal (dose V 1 r^m) := ((Marks.dose_cont V 1).pow m).measurable.ennreal_ofReal
  have hl : Measurable fun r : ↥Λ → ℝ => lag (N.mark φ) N.q r^m := (measurable_lag _ _).pow_const m
  have hp : ENNReal.ofReal (powerTime g w V 1 m) = window g w w 1 fun r => ENNReal.ofReal (dose V 1 r^m) := by
    rw [powerTime,ofReal_integral_eq_lintegral_ofReal (f := fun r => dose V 1 r^m) (Marks.ensemble_integrable g hw 1 ((Marks.dose_cont V 1).pow m))
      ((Marks.ensemble_bound g w 1).mono fun r hr => pow_nonneg (Marks.dose_nonneg hV hr.2) m),Lattice.ensemble_one g w hm]
  rw [hp,window]
  refine (final_law N.graph hl).le.trans ?_
  have hs : legUnit ν n*legUnit ν n = (((2:ℝ)^n)^3)^2*axial ν (2^n) := by
    rw [legUnit]
    have := Real.mul_self_sqrt hA.le
    linear_combination ((((2:ℝ)^n)^3)^2)*this
  have hlaw (c d : ↥Λ) : ∫⁻ t, lag (N.mark φ) N.q (t 0)^m ∂Bridge.Marked.law g 1 c d ≤ Bridge.Marked.total g 1 c d fun r => ENNReal.ofReal (dose V 1 r^m) := by
    rw [Bridge.Marked.law_total g 1 c d hm]
    refine lintegral_mono_ae ((Bridge.Marked.law_bound g c d (q := 1) (by exact zero_le_one)).mono fun t ht => ?_)
    have hd := Marks.dose_nonneg hV ht.2
    refine (pow_le_pow_left' (?_ : lag (N.mark φ) N.q (t 0) ≤ ENNReal.ofReal (dose V 1 (t 0))) m).trans_eq (ENNReal.ofReal_pow hd m).symm
    rw [dose,ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hV x) (sub_nonneg.mpr (ht.2 x))]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [ENNReal.ofReal_mul (hV x)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have := h₃ (point n x.val)
    rw [flatten,← Full.place_point] at this
    exact div_le_div_of_nonneg_right this hU'.le
  have hlegs (c d : ↥Λ) : N.spot κ c*N.raw f d ≤ ENNReal.ofReal (w c)*ENNReal.ofReal (w d) := by
    have k₁ := h₁ (point n c.val)
    have k₂ := h₂ (point n d.val)
    rw [flatten,← Full.place_point] at k₁ k₂
    have e : N.spot κ c*N.raw f d = ENNReal.ofReal (κ (place n 0 c.val)/legUnit ν n*(f (place n 0 d.val)/legUnit ν n)) := by
      change ENNReal.ofReal (κ (place n 0 c.val)/((((2:ℝ)^n)^3)^2*axial ν (2^n)))*ENNReal.ofReal (f (place n 0 d.val)) = _
      rw [← ENNReal.ofReal_mul (div_nonneg (hκ _) (by positivity)),← hs]
      congr 1
      field_simp
    rw [e,← ENNReal.ofReal_mul (hw c)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (div_le_div_of_nonneg_right k₁ hU.le) (div_le_div_of_nonneg_right k₂ hU.le) (div_nonneg (hf _) hU.le) (hw c))
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul' (hlegs c d) (hlaw c d)

/-- The height times the plateau of radius L. -/
def slab (K L : ℕ) (X : Point 2) : ℝ := K*cap L X

theorem slab_nonneg (K L : ℕ) (X : Point 2) : 0 ≤ slab K L X := mul_nonneg (Nat.cast_nonneg _) ((cap_bump L).nonneg X)

theorem slab_bump (K L : ℕ) : Bump (slab K L) K (L+1) :=
  ⟨slab_nonneg K L,fun X => mul_le_of_le_one_right (Nat.cast_nonneg _) ((cap_bump L).upper X),fun X hX => (cap_bump L).support X (right_ne_zero_of_mul hX)⟩

theorem below_slab {K L : ℕ} (hf : Window f ρ) (hL : ρ ≤ L) (hK : ∀ x, f x ≤ K) (X : Point 2) : flatten f X ≤ slab K L X := by
  by_cases h : flatten f X = 0
  · rw [h]; exact slab_nonneg K L X
  · have h₁ : ‖(WithLp.toLp 2 X : Space)‖ ≤ ρ := by
      by_contra hn
      exact h (hf.outside _ (not_le.mp hn))
    rw [slab,cap_one ((flat_le (WithLp.toLp 2 X)).trans (h₁.trans hL)),mul_one]
    exact hK _

/-- The moments of the time in all slabs are bounded in large boxes. -/
def Timely (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℕ → ℕ → ℕ → ℝ) (K L m : ℕ) : Demand := fun v _ Λ =>
  powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (Lattice.leg ν v (slab K L))) (inside Λ (Lattice.mark ν v (slab K L))) 1 m ≤ C K L m

/-- The high moments of the time in all small cells have a small sum in large boxes. -/
def Grained (ν : ProbabilityMeasure (SpinConfiguration 2)) (o : ℕ → ℕ → ℕ) (K L j N : ℕ) : Demand := fun v _ Λ =>
  ∀ ψ : Site → Point 2 → ℝ, (∀ z, 0 ≤ ψ z) → (∀ z X, ψ z X ≤ K) → (∀ z X, ψ z X ≠ 0 → ∀ k, |(2:ℝ)^j*X k-z k| ≤ (1:ℕ)) →
    ∑ z ∈ box ((L+1)*2^j), powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (Lattice.leg ν v (slab K L))) (inside Λ (Lattice.mark ν v (ψ z))) 1 (o K L) ≤
      1/((N:ℝ)+1)

/-- One condition on the boxes for all moments. -/
theorem exists_crates_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν) (hscope : Long.Profile.Scope ν η P) (hη : 0 < η) (hη' : η < 1/8) :
    ∃ (r : Demand) (C : ℕ → ℕ → ℕ → ℝ) (o : ℕ → ℕ → ℕ), r.Ample ∧ (∀ K L m, 0 ≤ C K L m) ∧
      ∀ (v : ℕ → ℕ) (𝒰 : Ultrafilter ℕ), Limit.Joint ν η atTop v → (∀ᶠ i in atTop, P (v i)) → (𝒰:Filter ℕ) ≤ atTop → ∀ Λ : ℕ → Finset Site, (∀ i, r (v i) 0 (Λ i)) →
        (∀ K L m, ∀ᶠ i in (𝒰:Filter ℕ), Timely ν C K L m (v i) 0 (Λ i)) ∧
          ∀ K L N, ∃ j₀, ∀ j ≥ j₀, ∀ᶠ i in (𝒰:Filter ℕ), Grained ν o K L j N (v i) 0 (Λ i) := by
  have h₁ (K L m : ℕ) := mark_time_on hν hscope hη hη' (slab_bump K L) (slab_bump K L) m
  have h₂ (K L : ℕ) := grain_sum_on hν hscope hη hη' (slab_bump K L) (Nat.cast_nonneg (α := ℝ) K) 1
  choose C hC hc using h₁
  choose o ho hg using h₂
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  obtain ⟨e',he'⟩ := exists_surjective_nat (ℕ × ℕ × ℕ × ℕ)
  obtain ⟨r₁,hr₁,k₁⟩ := Demand.collect fun n => Timely ν C (e n).1 (e n).2.1 (e n).2.2
  obtain ⟨r₂,hr₂,k₂⟩ := Demand.collect fun n => Grained ν o (e' n).1 (e' n).2.1 (e' n).2.2.1 (e' n).2.2.2
  refine ⟨_,C,o,hr₁.and hr₂,hC,fun v 𝒰 hj hv h𝒰 Λ hΛ => ⟨fun K L m => ?_,fun K L N => ?_⟩⟩
  · obtain ⟨n,hn⟩ := he (K,L,m)
    filter_upwards [h𝒰 (hj.grows.eventually (hc K L m)),h𝒰 hv,h𝒰 (hj.grows.eventually (eventually_ge_atTop n))] with i i₁ i₂ i₃
    have h := k₁ n (v i) 0 (Λ i) i₃ (hΛ i).1
    rw [hn] at h
    exact h (i₁ i₂)
  · obtain ⟨j₀,hj₀⟩ := hg K L (1/((N:ℝ)+1)) (by positivity)
    refine ⟨j₀,fun j hjj => ?_⟩
    obtain ⟨n,hn⟩ := he' (K,L,j,N)
    filter_upwards [h𝒰 (hj.grows.eventually (hj₀ j hjj)),h𝒰 hv,h𝒰 (hj.grows.eventually (eventually_ge_atTop n))] with i i₁ i₂ i₃
    have h := k₂ n (v i) 0 (Λ i) i₃ (hΛ i).2
    rw [hn] at h
    exact h (i₁ i₂)

theorem exists_crates (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F) (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8) :
    ∃ (r : Demand) (C : ℕ → ℕ → ℕ → ℝ) (o : ℕ → ℕ → ℕ), r.Ample ∧ (∀ K L m, 0 ≤ C K L m) ∧
      ∀ (v : ℕ → ℕ) (𝒰 : Ultrafilter ℕ), Limit.Joint ν η atTop v → (𝒰:Filter ℕ) ≤ atTop → ∀ Λ : ℕ → Finset Site, (∀ i, r (v i) 0 (Λ i)) →
        (∀ K L m, ∀ᶠ i in (𝒰:Filter ℕ), Timely ν C K L m (v i) 0 (Λ i)) ∧
          ∀ K L N, ∃ j₀, ∀ j ≥ j₀, ∀ᶠ i in (𝒰:Filter ℕ), Grained ν o K L j N (v i) 0 (Λ i) :=
  by
    obtain ⟨r,C,o,hr,hC,h⟩ := exists_crates_on hν
      (Long.Profile.Scope.of_vanishing hν hF hW hη hη') hη hη'
    exact ⟨r,C,o,hr,hC,fun v 𝒰 hj => h v 𝒰 hj hj.selected⟩

theorem exists_height (hκ : Window κ ρ) (hf : Window f ρ) (hφ : Window φ ρ) : ∃ K : ℕ, (∀ x, κ x ≤ K) ∧ (∀ x, f x ≤ K) ∧ ∀ x, φ x ≤ K := by
  obtain ⟨A,_,ha⟩ := Order.Window.bounded hκ
  obtain ⟨B,_,hb⟩ := Order.Window.bounded hf
  obtain ⟨C,_,hc⟩ := Order.Window.bounded hφ
  obtain ⟨K,hK⟩ := exists_nat_ge (max A (max B C))
  exact ⟨K,fun x => (ha x).trans ((le_max_left _ _).trans hK),fun x => (hb x).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hK),
    fun x => (hc x).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hK)⟩

/-- The powers of the clock of one window are bounded in large free boxes. -/
theorem crate_power (hν : IsFreeBoundaryState betaChi ν) {C : ℕ → ℕ → ℕ → ℝ} {Λ : ℕ → Finset Site} (o : ∀ i, ↥(Λ i))
    (h : ∀ K L m, ∀ᶠ i in (𝒰:Filter ℕ), Timely ν C K L m (v i) 0 (Λ i)) (hκ : Window κ ρ) (hf : Window f ρ) (hφ : Window φ ρ) (m : ℕ) :
    ∃ T : ℝ≥0∞, T ≠ ⊤ ∧ ∀ᶠ i in (𝒰:Filter ℕ), final (media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).graph
      ((media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).spot κ) []
        ((media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).raw f)
          (fun r => lag ((media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).mark φ)
            (media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).q r^m)
              (media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).q ≤ T := by
  obtain ⟨K,k₁,k₂,k₃⟩ := exists_height hκ hf hφ
  obtain ⟨L,hL⟩ := exists_nat_ge ρ
  refine ⟨_,ENNReal.ofReal_ne_top (r := C K L m),?_⟩
  filter_upwards [h K L m] with i hi
  exact (final_power hν (o i) (v i) m (slab_nonneg K L) (slab_nonneg K L) hκ.nonneg hf.nonneg (below_slab hκ hL k₁) (below_slab hf hL k₂)
    (below_slab hφ hL k₃)).trans (ENNReal.ofReal_le_ofReal hi)

/-- All loads between local windows are bounded in large free boxes. -/
theorem crate_load (hν : IsFreeBoundaryState betaChi ν) {C : ℕ → ℕ → ℕ → ℝ} {Λ : ℕ → Finset Site} (o : ∀ i, ↥(Λ i))
    (h : ∀ K L m, ∀ᶠ i in (𝒰:Filter ℕ), Timely ν C K L m (v i) 0 (Λ i)) (hκ : Window κ ρ) (l : List (Space → ℝ)) (f : Space → ℝ)
    (hl : Windows l ρ) (hf : Window f ρ) : ∃ T : ℝ≥0∞, T ≠ ⊤ ∧ ∀ᶠ i in (𝒰:Filter ℕ),
      load (media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).graph
        ((media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).spot κ)
          (l.map (media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).mark)
            ((media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).raw f)
              (media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).q ≤ T := by
  -- one window above all marks
  obtain ⟨χ,hχ,hle⟩ : ∃ χ, Window χ ρ ∧ ∀ φ ∈ l, ∀ x, φ x ≤ χ x := by
    clear h
    induction l with
    | nil => exact ⟨κ,hκ,fun φ h => absurd h List.not_mem_nil⟩
    | cons φ l ih =>
      obtain ⟨χ,hχ,h⟩ := ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
      have hφ := hl φ List.mem_cons_self
      refine ⟨fun x => φ x+χ x,⟨hφ.continuous.add hχ.continuous,fun x => add_nonneg (hφ.nonneg x) (hχ.nonneg x),
        fun x hx => by rw [hφ.outside x hx,hχ.outside x hx,add_zero]⟩,fun ψ hψ x => ?_⟩
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact le_add_of_nonneg_right (hχ.nonneg x)
      · exact (h ψ hψ x).trans (le_add_of_nonneg_left (hφ.nonneg x))
  obtain ⟨T,hT,ht⟩ := crate_power hν o h hκ hf hχ l.length
  refine ⟨T,hT,ht.mono fun i hi => le_trans ?_ hi⟩
  let N := media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i
  have h₁ := final_total N.graph (σ := N.spot κ) (τ := N.raw f) N.nonneg (l.map N.mark)
  have h₂ : load N.graph (N.spot κ) (l.map N.mark) (N.raw f) N.q ≤ final N.graph (N.spot κ) [] (N.raw f) (tally (l.map N.mark) N.q) N.q := by
    rw [h₁]
    exact List.single_le_sum (fun x _ => zero_le) _ (List.mem_map.mpr ⟨l.map N.mark,List.mem_permutations.mpr (List.Perm.refl _),rfl⟩)
  refine h₂.trans (final_mono N.graph N.nonneg fun r _ _ => ?_)
  have hm (φ : Space → ℝ) (hφ : φ ∈ l) : lag (N.mark φ) N.q r ≤ lag (N.mark χ) N.q r :=
    Finset.sum_le_sum fun x _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hle φ hφ _) (by
      have := N.volume_pos; have := N.time_pos; positivity))) _
  rw [tally,List.map_map]
  clear h₁ h₂ hi ht hT hle hl h
  induction l with
  | nil => simp
  | cons φ l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul' (hm φ List.mem_cons_self) (ih fun ψ hψ => hm ψ (List.mem_cons_of_mem _ hψ))

/-- Close cells are negligible in large free boxes. -/
theorem crate_sparse (hν : IsFreeBoundaryState betaChi ν) {C : ℕ → ℕ → ℕ → ℝ} {p : ℕ → ℕ → ℕ} {Λ : ℕ → Finset Site} (o : ∀ i, ↥(Λ i))
    (h : ∀ K L m, ∀ᶠ i in (𝒰:Filter ℕ), Timely ν C K L m (v i) 0 (Λ i))
    (h' : ∀ K L N, ∃ j₀, ∀ j ≥ j₀, ∀ᶠ i in (𝒰:Filter ℕ), Grained ν p K L j N (v i) 0 (Λ i)) (hρ : ρ₁ ≤ ρ) :
    Sparse 𝒰 (media hν v (fun i => full (crate (Λ i) (o i))) fun _ => full_nonneg _) ρ₁ ρ := by
  intro κ f φ hκ hf hφ L hL ε hε
  let N := media hν v (fun i => full (crate (Λ i) (o i))) fun _ => full_nonneg _
  have hφρ := Order.Window.mono hφ hρ
  obtain ⟨K,k₁,k₂,k₃⟩ := exists_height hκ hf hφρ
  obtain ⟨T₀,t₀,h₀⟩ := crate_power hν o h hκ hf hφρ 0
  obtain ⟨T₂,t₂,h₂⟩ := crate_power hν o h hκ hf hφρ 2
  obtain ⟨T₆,t₆,h₆⟩ := crate_power hν o h hκ hf hφρ 6
  obtain ⟨e,he,hee⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e+ENNReal.ofReal e+ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | ht
    · exact ⟨1,one_pos,le_top⟩
    · have h := ENNReal.toReal_pos hε ht
      refine ⟨ε.toReal/3,by positivity,?_⟩
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))).trans (ENNReal.ofReal_toReal ht).le
  let B := (T₀+T₂+T₆).toReal+1
  have hB : 0 < B := by positivity
  have hTB : T₀+T₂+T₆ ≤ ENNReal.ofReal B := by
    refine (ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨t₀,t₂⟩,t₆⟩)).ge.trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_add_of_nonneg_right zero_le_one
  let θ := e/(343*B)
  have hθ : 0 < θ := by positivity
  have hθB : ENNReal.ofReal (343*θ)*ENNReal.ofReal B = ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [θ]
    field_simp
  let m := p K L
  let A := 343/(4*θ*θ^m)
  have hA : 0 < A := by positivity
  obtain ⟨Q,hQ⟩ := exists_nat_gt (A/e)
  obtain ⟨j₀,hj₀⟩ := h' K L Q
  refine ⟨j₀,fun j hjj => ?_⟩
  filter_upwards [h₀,h₂,h₆,hj₀ j hjj] with i i₀ i₂ i₆ ig
  have hcells : ∑ z ∈ box (L*2^j), final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun r => lag ((N i).mark (cell j φ z)) (N i).q r^m) (N i).q ≤
      ENNReal.ofReal (e/A) := by
    let ψ (z : Site) : Point 2 → ℝ := flatten (cell j φ z)
    have ψ₀ (z : Site) (X : Point 2) : 0 ≤ ψ z X := (cell_window hφ j z).nonneg _
    have hg := ig ψ (fun z X => ψ₀ z X) (fun z X => (cell_le hφ.nonneg j z _).trans (k₃ _))
      fun z X hX k => by rw [Nat.cast_one]; exact (Local.tent_support (right_ne_zero_of_mul hX) k).le
    have hpw (V : ↥(Λ i) → ℝ) (hV : 0 ≤ V) : 0 ≤ powerTime (freeGraph betaChi_pos.le (Λ i)) (inside (Λ i) (Lattice.leg ν (v i) (slab K L))) V 1 m :=
      integral_nonneg_of_ae ((Marks.ensemble_bound _ _ 1).mono fun r hr => pow_nonneg (Marks.dose_nonneg hV hr.2) m)
    have hmk (z : Site) : 0 ≤ inside (Λ i) (Lattice.mark ν (v i) (ψ z)) := fun x => div_nonneg (ψ₀ z _) (markUnit_pos hν _).le
    refine (Finset.sum_le_sum fun z _ => final_power (ψ := ψ z) hν (o i) (v i) m (slab_nonneg K L) (ψ₀ z) hκ.nonneg hf.nonneg
      (below_slab hκ hL k₁) (below_slab hf hL k₂) fun X => le_rfl).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hpw _ (hmk z)]
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg (fun _ hw => Local.box_grow (Nat.le_succ L) hw) fun z _ _ => hpw _ (hmk z)).trans (hg.trans ?_))
    rw [div_lt_iff₀ he] at hQ
    rw [div_le_div_iff₀ (by positivity) hA]
    linarith only [hQ,he]
  refine (near_load (N i) ((N i).spot κ) f hφ (hρ.trans hL) j m hθ hθ).trans (le_trans ?_ hee)
  have n₀ : final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun _ => 1) (N i).q ≤ T₀ := by
    refine le_trans (le_of_eq ?_) i₀
    congr 1
    funext r
    exact (pow_zero _).symm
  have b₁ : T₀+T₂ ≤ T₀+T₂+T₆ := le_self_add
  have b₂ : T₀+T₆ ≤ T₀+T₂+T₆ := add_le_add_left le_self_add _
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (mul_le_mul_right ((add_le_add n₀ i₂).trans (b₁.trans hTB)) _).trans_eq hθB
  · exact (mul_le_mul_right ((add_le_add n₀ i₆).trans (b₂.trans hTB)) _).trans_eq hθB
  · refine (mul_le_mul_right hcells _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hA.le]
    congr 1
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
