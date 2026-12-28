module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Medium
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Site
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TripodBound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Chosen

/-!
# Uniform bounds for the readings on a chart

Only the graph responses on the intact panel enter. Distinct panel
vertices have distinct lattice displacements from the tested vertex.
The resulting two sums fit inside the free two- and four-point sums
even when the original graph is periodic.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory Filter QFTInfra.Foundation NonGaussian Bridge Bridge.Chain Bridge.Chain.Marks
open Threshold
open Height.Wave (Space)
open Relative (duration)
open Relative.Probe (frame frame_span)
open NearLeg (width)
open Critical (slidingConstant slidingConstant_pos)
open Long.Cone.State (Window place)
open Long.Cone.Order (near cross)
open Arrival
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M v : ℕ} {S : Arrival}
    {f h : Space → ℝ} {ρ p C : ℝ}

theorem panel_inverse (hM : 16 ≤ M) (h : S.Ready M v) :
    Set.LeftInvOn S.P S.loc (S.panel v) :=
  fun x hx => h.left x (panel_subset hM (mem_panel.mp hx))

theorem panel_image (hM : 16 ≤ M) (h : S.Ready M v) :
    (S.panel v).image S.loc = frame S.o v := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact mem_panel.mp hy
  · intro hx
    have he := h.right x (panel_subset hM hx)
    exact ⟨S.P x,mem_panel.mpr (he.symm ▸ hx),he⟩

theorem panel_card (hM : 16 ≤ M) (h : S.Ready M v) :
    ((S.panel v).card : ℝ) = 32^3 * ((2:ℝ)^v)^3 := by
  rw [← Finset.card_image_of_injOn (panel_inverse hM h).injOn, panel_image hM h]
  exact Adaptive.frame_count _ _

theorem panel_total (h : S.Ready M v) (hM : 16 ≤ M) :
    ∑ y, onPanel S v y = ENNReal.ofReal (32^3 * ((2:ℝ)^v)^3) := by
  simp only [onPanel, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rw [← panel_card hM h, ENNReal.ofReal_natCast]

theorem displacements (hM : 16 ≤ M) (h : S.Ready M v) (y : S.I) (hy : y ∈ S.panel v) :
    Set.InjOn (fun a => S.loc a - S.loc y) (S.panel v) ∧
      (S.panel v).image (fun a => S.loc a - S.loc y) ⊆ box (32*2^v) := by
  refine ⟨fun _ ha _ hb he => (panel_inverse hM h).injOn ha hb (sub_left_injective he), ?_⟩
  rintro _ hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  exact frame_span (mem_panel.mp hy) (mem_panel.mp ha)

theorem frame_row (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M)
    (h : S.Ready M v) (hg : S.Bounds ν v) (y : S.I) (hy : y ∈ S.panel v) :
    ∑ b ∈ S.panel v, response S.graph S.q b y ≤ 2*(slidingConstant*32^2)*boxSum ν (2^v) := by
  obtain ⟨hi,hs⟩ := displacements hM h y hy
  refine (Finset.sum_le_sum fun b hb => hg.twice hν b hb y hy).trans ?_
  rw [← Finset.mul_sum, mul_assoc (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have he : ∑ b ∈ S.panel v, twoPoint ν (S.loc b - S.loc y) ≤ boxSum ν (32*2^v) := by
    rw [← Finset.sum_image (f := twoPoint ν) hi]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => twoPoint_nonneg hν _
  refine he.trans ?_
  simpa only [Nat.cast_ofNat] using
    NearLeg.box_multiple hν (by positivity : 0 < (2:ℕ)^v) (by decide : 0 < 32)

theorem site_bound (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) : ∃ C : ℝ, 0 < C ∧
      ∀ (S : Arrival) (v : ℕ), S.Ready M v → S.Bounds ν v → ∀ y ∈ S.panel v,
        ∑ a ∈ S.panel v, ∑ b ∈ S.panel v, pairResponse S.graph S.q a b y / 2 ≤
          C * duration ν p v * boxSum ν (2^v) := by
  obtain ⟨K,hK,hk⟩ := Adaptive.site_free hν hp hp'
  refine ⟨2*K, by positivity, fun S v h hg y hy => ?_⟩
  obtain ⟨hi,hs⟩ := displacements hM h y hy
  let z := fun a => S.loc a - S.loc y
  have hb (a : S.I) (ha : a ∈ S.panel v) (b : S.I) (hb : b ∈ S.panel v) :
      pairResponse S.graph S.q a b y / 2 ≤ 2 * (fourPoint ν 0 0 (z a) (z b) / 2) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((hg.marked _ ha _ hb _ hy).trans ?_) zero_le_two
    refine (mul_le_mul_of_nonneg_right (factor_le _) (Lattice.vertex_nonneg hν _ _ _)).trans_eq ?_
    rw [Bridge.Chain.Local.vertex_four hν, StatisticalMechanics.free_unique hν free_at_chi]
    exact congrArg ((2:ℝ) * ·) (Residence.fourPoint_center ..)
  have hn (a b : Site) : 0 ≤ fourPoint ν 0 0 a b / 2 :=
    div_nonneg (Adaptive.fourPoint_sign hν _ _ _) zero_le_two
  refine (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb' => hb a ha b hb').trans ?_
  simp only [← Finset.mul_sum]
  rw [mul_assoc (2:ℝ) K, mul_assoc (2:ℝ)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hk v)) zero_le_two
  calc
    _ = ∑ a ∈ (S.panel v).image z, ∑ b ∈ (S.panel v).image z, fourPoint ν 0 0 a b / 2 := by
      rw [Finset.sum_image hi]
      exact Finset.sum_congr rfl fun a _ =>
        (Finset.sum_image (f := fun b => fourPoint ν 0 0 (z a) b / 2) hi).symm
    _ ≤ _ := (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg hs
      fun b _ _ => hn a b).trans (Finset.sum_le_sum_of_subset_of_nonneg hs
        fun a _ _ => Finset.sum_nonneg fun b _ => hn a b)

theorem state_upper (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) (hρ : ρ < 16) (hC : 0 ≤ C) (hf : Window f ρ) (hh : Window h ρ) (D : ℝ) :
    ∃ K : ℝ, ∀ (S : Arrival) (v : ℕ) (hS : S.Ready M v), S.Bounds ν v →
      width ν p v ≤ C * Qualification.amplitude ν (2^v) →
      boxSum ν (2^v) ≤ D * (((2:ℝ)^v)^3 * axial ν (2^v)) →
        ∀ y ∈ (medium hν v S hS.nonneg).within ρ,
          (medium hν v S hS.nonneg).one f S.q y + (medium hν v S hS.nonneg).two f h S.q y ≤ K := by
  obtain ⟨F,hF,hfF⟩ := Long.Cone.Order.Window.bounded hf
  obtain ⟨H,hH,hhH⟩ := Long.Cone.Order.Window.bounded hh
  obtain ⟨A,hA,ha⟩ := site_bound hν hp hp' hM
  have hs := slidingConstant_pos
  refine ⟨F*(2*(slidingConstant*32^2))*D + F*H*A*C*D,fun S v hS hg hw hb y hy => ?_⟩
  have hyP : y ∈ S.panel v := place_panel hρ ((medium hν v S hS.nonneg).mem_within.mp hy)
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hU : 0 < axial ν (2^v) := axial_pos hν _
  have hT := Qualification.amplitude_pos hν (2^v)
  have hX := boxSum_pos hν (2^v)
  have hin {k : Space → ℝ} (hk : Window k ρ) (z : S.I) (hz : z ∉ S.panel v) :
      k (place v S.o (S.loc z)) = 0 := hk.outside _ (not_le.mp fun h => hz (place_panel hρ h))
  have h₁ : near S.graph S.q y (fun b => f (place v S.o (S.loc b))) ≤ F * (2*(slidingConstant*32^2)*boxSum ν (2^v)) := by
    rw [near,← Finset.sum_subset (Finset.subset_univ (S.panel v)) fun b _ hz => by rw [hin hf b hz,zero_mul]]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (frame_row hν hM hS hg y hyP) hF.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    exact mul_le_mul_of_nonneg_right (hfF _) (response_nonneg ..)
  have h₂ : cross S.graph S.q y (fun b => f (place v S.o (S.loc b))) (fun b => h (place v S.o (S.loc b))) ≤
      F * H * (A * duration ν p v * boxSum ν (2^v)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha S v hS hg y hyP)
      (mul_nonneg hF.le hH.le))
    rw [cross,Finset.sum_div,← Finset.sum_subset (Finset.subset_univ (S.panel v)) fun a _ hz => by
      simp only [hin hf a hz,zero_mul,Finset.sum_const_zero,zero_div],Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_div,← Finset.sum_subset (Finset.subset_univ (S.panel v)) fun b _ hz => by
      simp only [hin hh b hz,mul_zero,zero_mul,zero_div],Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hfF _) (hhH _) (hh.nonneg _) hF.le)
      (div_nonneg (pairResponse_nonneg _ hS.nonneg ..) zero_le_two)
  refine add_le_add ?_ ?_
  · change near S.graph S.q y (fun b => f (place v S.o (S.loc b))) / (((2:ℝ)^v)^3 * axial ν (2^v)) ≤ _
    rw [div_le_iff₀ (mul_pos hV hU)]
    have := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ F*(2*(slidingConstant*32^2)))
    linarith only [h₁,this]
  · change cross S.graph S.q y (fun b => f (place v S.o (S.loc b))) (fun b => h (place v S.o (S.loc b))) /
      ((((2:ℝ)^v)^3)^2 * axial ν (2^v) * Qualification.amplitude ν (2^v)) ≤ _
    rw [div_le_iff₀ (by positivity)]
    refine h₂.trans ?_
    rw [duration]
    have hw₀ := (NearLeg.width_pos hν p v).le
    calc F*H*(A*(((2:ℝ)^v)^3*width ν p v)*boxSum ν (2^v)) =
        F*H*A*((2:ℝ)^v)^3*(width ν p v*boxSum ν (2^v)) := by ring
      _ ≤ F*H*A*((2:ℝ)^v)^3*(C*Qualification.amplitude ν (2^v)*(D*(((2:ℝ)^v)^3*axial ν (2^v)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hw hb hX.le (by positivity)) (by positivity)
      _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
