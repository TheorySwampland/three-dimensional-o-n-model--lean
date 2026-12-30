module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Slack
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translation differences by one cell and constants do not change the
root gradient. The limit vector after subtraction of such a function is
a true potential of the letter law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Filter Finset Function MeasureTheory StatisticalMechanics NonGaussian Reference
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Meet.Reading (Hilbert)
open Meet.Restart
open Meet.Restart.Layer (translate)
open Stress.Fixed.Construction.Mesh.Root (Block.index Block.mem_region Block.center Block.width)
open Recovery.Letter (Sensor)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal Topology
local notation "Ω" => SpinConfiguration 2

theorem supported_centered {A : Type} {K L : ℕ} {G : Ω → ℝ} (h : Supported (K*(2*L+1)) G) :
    Centered L K fun _ : Site → A => G := by
  refine ⟨⟨fun _ => rfl,fun _ => h.measurable,?_⟩,fun _ σ τ hx => h.depends fun x hh => hx x ?_⟩
  · obtain ⟨B,hB⟩ := h.bounded
    exact ⟨B,fun _ => hB⟩
  refine Block.mem_region.mpr ((box_mem_iff _ _).mpr fun j => ?_)
  have hw : (0:ℤ) < 2*L+1 := by positivity
  have hi : Block.index 0 L x j = (x j + L)/(2*L+1) := by simp [Block.index,Block.width]
  have h₁ := (box_mem_iff _ _).mp hh j
  push_cast at h₁
  rw [hi]
  constructor
  · rw [Int.le_ediv_iff_mul_le hw]
    linarith only [h₁.1,(Int.natCast_nonneg L)]
  · rw [← Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul hw]
    linarith only [h₁.2,(Int.natCast_nonneg L)]

/-- Each central vector has exponentially decaying canonical layers. -/
theorem vector_decays {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L m : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ} {H : (Site → A) → Ω → ℝ}
      (h : Reported ν p P κ δ), δ ≤ δ₀ → Centered L m H →
      ∃ d > (0:ℝ), ∃ D, Decays p 2 d D (canon h.entries_pos (h.vector H)) := by
  obtain ⟨δ₀,hδ₀,ht⟩ := vector_tail hν
  obtain ⟨C,hC,c,hc,hx⟩ := ht 1 one_pos
  refine ⟨δ₀,hδ₀,?_⟩
  intro A _ _ _ _ L m p P κ δ H h hδ hH
  let M := max 1 (∫ q, |lift H q|^4 ∂joint (reader P) ν)
  have hM : 1 ≤ M := le_max_left _ _
  let g := h.vector H
  let D := C*M*exp c + 2*‖g‖*exp (c*(2*m+33))
  have hg : MemLp g (2:ℕ) p.toMeasure ∧ lpNorm g (2:ℕ) p.toMeasure ≤ ‖g‖ :=
    ⟨Lp.memLp g,(toReal_eLpNorm).symm.le⟩
  have hl (n : ℕ) := lp_localize h.entries_pos one_le_two (box n) hg
  refine ⟨c/2,by positivity,_,canon_decays (D := D) h.entries_pos g hc ?_ fun r => ?_⟩
  · refine (hl 0).2.trans ?_
    have h₁ : 1 ≤ exp (c*(2*m+33)) := Real.one_le_exp (by positivity)
    have h₂ : 0 ≤ C*M*exp c := by positivity
    unfold D
    nlinarith only [h₁,h₂,norm_nonneg g]
  by_cases hr : 2*m+32 ≤ r
  · refine (hx h hδ hH hM (le_max_right _ _) hr (Nat.le_succ r)).trans ?_
    have h₁ : exp (-(c*r)) = exp c*exp (-(c*(r+1 : ℕ))) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h₁,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le
  · have a₁ := (lp_add one_le_two (hl (r+1)) (lp_neg (hl r))).2
    rw [← sub_eq_add_neg] at a₁
    refine le_trans a₁ ?_
    have h₁ : 1 ≤ exp (c*(2*m+33))*exp (-(c*(r+1 : ℕ))) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h₂ : (r:ℝ) ≤ 2*m+32 := by exact_mod_cast (not_le.mp hr).le
      push_cast
      nlinarith only [h₂,hc]
    have h₂ : 0 ≤ C*M*exp c*exp (-(c*(r+1 : ℕ))) := by positivity
    calc
      ‖g‖+‖g‖ ≤ 2*‖g‖*(exp (c*(2*m+33))*exp (-(c*(r+1 : ℕ)))) := by
        nlinarith only [h₁,norm_nonneg g]
      _ ≤ _ := by
        unfold D
        linarith only [h₂]

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L K : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem local_const (c : ℝ) : Local 0 fun (_ : Site → A) (_ : Ω) => c :=
  ⟨fun _ => rfl,fun _ => measurable_const,|c|,fun _ _ => le_rfl⟩

theorem difference_const (h : Reported ν p P κ δ) (c : ℝ) (i : Site) :
    Layer.difference p i (h.vector fun _ _ => c) = 0 := by
  have h₁ := ((Layer.difference p i).continuous.tendsto _).comp
    (full_localize h.entries_pos (h.vector fun _ _ => c))
  refine tendsto_nhds_unique h₁ (tendsto_const_nhds.congr fun n => ?_)
  change 0 = Layer.difference p i ((Hilbert.sample p h.entries_pos).localize (box n) _)
  rw [h.localize_vector ((local_const c).mono (Nat.zero_le n))]
  have hm (y : Recovery.Letter.Word A n) : mean P ν n (fun _ _ => c) y = c := by
    simp only [mean,integral_const,probReal_univ,one_smul]
  refine (difference_frozen (f := mean P ν n fun _ _ => c) (Classical.arbitrary A) fun w => ?_).symm
  rw [hm,hm]

theorem translate_const (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (hh : Homogeneous p) (c : ℝ) (u : Site) :
    translate hh u (h.vector fun _ _ => c) = h.vector fun _ _ => c :=
  (h.vector_carry hν hh (local_const c) u).symm

/-- A translation difference of spins is one of letter vectors. -/
theorem vector_jump (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (hh : Homogeneous p) {G : Ω → ℝ} (hG : Supported (K*(2*L+1)) G) (j : Fin 3) :
    h.vector (fun _ σ => G (StatisticalMechanics.shift (jump (2*L+1) j) σ) - G σ) =
      translate hh (Pi.single j 1) (h.vector fun _ => G) - h.vector fun _ => G := by
  have h₀ := (supported_centered (A := A) hG).toLocal
  have hv : (Pi.single j 1 : Site) ∈ box 1 := (box_mem_iff _ _).mpr fun i => by
    by_cases hi : i = j
    · subst i
      simp
    · simp [hi]
  have hc : Block.center 0 L (Pi.single j 1) = jump (2*L+1) j := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [Block.center,Block.width,jump]
    · simp [Block.center,Block.width,jump,hi]
  rw [← h.vector_carry hν hh h₀ (Pi.single j 1),
    ← h.vector_sub (h₀.carry (L := L) hv) (h₀.mono (Nat.le_add_right K 1))]
  refine congrArg h.vector (funext fun x => funext fun σ => ?_)
  simp only [carry,hc]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem jump_local {G : Ω → ℝ} (hG : Supported (K*(2*L+1)) G) (j : Fin 3) :
    Local (K+1) fun (_ : Site → A) σ => G (StatisticalMechanics.shift (jump (2*L+1) j) σ) - G σ := by
  obtain ⟨B,hB⟩ := hG.bounded
  exact ⟨fun _ => rfl,fun _ => (hG.measurable.comp (continuous_shift _).measurable).sub hG.measurable,
    B+B,fun _ σ => (abs_sub _ _).trans (add_le_add (hB _) (hB _))⟩

theorem vector_flux (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (hh : Homogeneous p) {G : Fin 3 → Ω → ℝ} (c : ℝ) (hG : ∀ j, Supported (K*(2*L+1)) (G j)) :
    h.vector (fun _ σ => flux (2*L+1) G σ + c) = ∑ j, (translate hh (Pi.single j 1)
      (h.vector fun _ => G j) - h.vector fun _ => G j) + h.vector fun _ _ => c := by
  have hU (j : Fin 3) := jump_local (A := A) (hG j) j
  refine (h.vector_add (Local.sum univ fun j _ => hU j)
    ((local_const c).mono (Nat.zero_le _))).trans (congrArg (· + _) ?_)
  rw [h.vector_sum univ fun j _ => hU j]
  exact sum_congr rfl fun j _ => vector_jump hν h hh (hG j) j

omit [Nonempty A] in
theorem difference_gauge (hh : Homogeneous p) (i u : Site) {V V₀ w : Hilbert p} (g : Fin 3 → Hilbert p)
    (hV : V = V₀ - (∑ j, (translate hh (Pi.single j 1) (g j) - g j) + w))
    (hw : Layer.difference p i (translate hh u w) = 0) :
    Layer.difference p i (translate hh u V) = Layer.difference p i (translate hh u V₀) -
      ∑ j, (Layer.difference p i (translate hh (u + Pi.single j 1) (g j)) -
        Layer.difference p i (translate hh u (g j))) := by
  rw [hV,map_sub,map_add,map_sub,map_add,hw,add_zero,map_sum,map_sum]
  refine congrArg (_ - ·) (sum_congr rfl fun j _ => ?_)
  rw [map_sub,map_sub,Layer.translate_add]
  rfl

end

private theorem sum_split {M : Type*} [AddCommGroup M] (B : Finset Site) (w : M) {f f₀ : Site → M}
    {e : Fin 3 → Site → M} (h : ∀ u, f u = f₀ u - ∑ j, e j u) :
    w - ∑ u ∈ B, f₀ u + ∑ j, ∑ u ∈ B, e j u = w - ∑ u ∈ B, f u := by
  rw [sum_congr rfl fun u _ => h u,sum_sub_distrib,sum_comm]
  abel

private theorem jumps_vanish {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p) (i e : Site) {g : Hilbert p}
    {d D : ℝ} (hd : 0 < d) (hD : Decays p 2 d D (canon hp g)) {b : ℕ → Finset Site}
    (hb : Tendsto b atTop atTop) : Tendsto (fun N => ∑ u ∈ b N,
      (Layer.difference p i (translate hh (u+e) g) - Layer.difference p i (translate hh u g)))
        atTop (𝓝 0) := by
  have h₁ := canon_gradient hp g hh hd le_rfl hD i
  have h₂ := (Equiv.addRight e).hasSum_iff.mpr h₁
  have h₃ := (h₂.comp hb).sub (h₁.comp hb)
  rw [sub_self] at h₃
  exact h₃.congr fun N => (sum_sub_distrib _ _).symm

/-- The limit after subtraction of a translation difference and a constant. -/
theorem gauge {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) : ∃ δ₀ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L K : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ} (h : Reported ν p P κ δ), δ ≤ δ₀ →
      ∀ (hh : Homogeneous p) {G : Fin 3 → Ω → ℝ} (c : ℝ), (∀ j, Supported (K*(2*L+1)) (G j)) →
      ∀ {V : Hilbert p} {d D : ℝ}, 0 < d →
      Tendsto (fun R => h.vector (rung P (fun σ => flux (2*L+1) G σ + c) R)) atTop (𝓝 V) →
      Decays p 2 d D (canon h.entries_pos V) → Potential hh (canon h.entries_pos V) := by
  obtain ⟨δ₁,hδ₁,hlim⟩ := whole_limit hν
  obtain ⟨δ₂,hδ₂,hclimb⟩ := climb hν
  obtain ⟨δ₃,hδ₃,hdec⟩ := vector_decays hν
  refine ⟨min δ₁ (min δ₂ δ₃),lt_min hδ₁ (lt_min hδ₂ hδ₃),?_⟩
  intro A _ _ _ _ L K p P κ δ h hδ hh G c hG V d D hd hV hD
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp hδ
  obtain ⟨e₂,e₃⟩ := le_min_iff.mp e₂
  have hc₀ := supported_centered (A := A) (L := L) (Supported.zero (0*(2*L+1)))
  obtain ⟨V₀,hV₀⟩ := (hclimb κ h.positive h.one).1 h e₂ hc₀
  have hJl : Local (K+1) fun (_ : Site → A) σ => flux (2*L+1) G σ + c :=
    (Local.sum univ fun j _ => jump_local (hG j) j).add ((local_const c).mono (Nat.zero_le _))
  have hVe : V = V₀ - h.vector (fun _ σ => flux (2*L+1) G σ + c) := by
    refine tendsto_nhds_unique hV ((hV₀.sub_const _).congr fun R => ?_)
    have h₁ := (centered_rung h hc₀ R).toLocal
    rw [← h.vector_sub (h₁.mono (show R+1+0 ≤ R+1+0+(K+1) by omega)) (hJl.mono (by omega))]
    refine congrArg h.vector (funext fun x => funext fun σ => ?_)
    unfold rung
    ring
  rw [vector_flux hν h hh c hG] at hVe
  have hbox : Tendsto (fun N : ℕ => box (4*(N/64))) atTop atTop :=
    (tendsto_atTop_finset_of_monotone (fun _ _ => Critical.Cut.box_subset) fun x => by
      obtain ⟨m,hm⟩ := (eventually_subset_box {x}).exists
      exact ⟨m,hm (mem_singleton_self x)⟩).comp
      ((tendsto_id.const_mul_atTop' (by norm_num)).comp (Nat.tendsto_div_const_atTop (by norm_num)))
  refine canon_potential h.entries_pos V hh hd le_rfl hD (n := fun N => 4*(N/64))
    ((tendsto_id.const_mul_atTop' (by norm_num)).comp (Nat.tendsto_div_const_atTop (by norm_num)))
      fun i => ?_
  have hE (j : Fin 3) : Tendsto (fun N : ℕ => ∑ u ∈ box (4*(N/64)),
      (Layer.difference p i (translate hh (u + Pi.single j 1) (h.vector fun _ => G j)) -
        Layer.difference p i (translate hh u (h.vector fun _ => G j)))) atTop (𝓝 0) := by
    obtain ⟨d',hd',D',hD'⟩ := hdec h e₃ (supported_centered (A := A) (hG j))
    exact jumps_vanish h.entries_pos hh i (Pi.single j 1) hd' hD' hbox
  have h₁ := (hlim h e₁ hh hV₀ i).add (tendsto_finsetSum univ fun j _ => hE j)
  simp only [add_zero,sum_const_zero] at h₁
  refine h₁.congr fun N => sum_split _ _ fun u => ?_
  exact difference_gauge hh i u _ hVe (by rw [translate_const hν h hh,difference_const h])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
