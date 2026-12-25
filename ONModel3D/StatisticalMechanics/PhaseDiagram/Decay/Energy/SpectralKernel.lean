module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Definition
public import NonzeroQFT.SpectralPacketJoint
public import NonzeroQFT.HankelLaplace
public import NonzeroQFT.HankelSpectrum

/-! The joint spectral measure of a real reflection positive kernel of a
positive time and a transverse displacement, used for both mirrors in
summable/laplacian.md. Hankel positivity gives the energies, Bochner's theorem
gives the transverse momenta. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (packetMatrixQuadratic HasSpatialPacketPositivity HasSpatialPacketEnergies
    exists_packetPowerFourier_of_spatialPacket packetPowerFourier packetEnergyFourier
    packetEnergyMeasure ae_nonneg_packetEnergyMeasure packetEnergyFourier_packetEnergyMeasure
    HankelPositive)
open scoped NNReal

/-- A real kernel of a positive time and a transverse displacement, reflection
positive in the time and bounded away from time zero. -/
structure TimePositive (K : ℝ → Plane → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry K) {w | 0 < w.1}
  even : ∀ t y, K t (-y) = K t y
  bound : ∀ d : ℝ, 0 < d → ∃ C : ℝ, ∀ t, d ≤ t → ∀ y, |K t y| ≤ C
  positive : ∀ (I : Type) [Fintype I] (s : I → ℝ) (y : I → Plane) (c : I → ℝ),
    (∀ i, 0 < s i) → 0 ≤ ∑ i, ∑ j, c i * c j * K (s i + s j) (y i - y j)

variable {K : ℝ → Plane → ℝ} {d : ℝ}

theorem TimePositive.complex (h : TimePositive K) {I : Type} [Fintype I] (s : I → ℝ)
    (y : I → Plane) (c : I → ℂ) (hs : ∀ i, 0 < s i) :
    (∑ i, ∑ j, star (c i) * c j * (K (s i + s j) (y j - y i) : ℂ)).im = 0 ∧
      0 ≤ (∑ i, ∑ j, star (c i) * c j * (K (s i + s j) (y j - y i) : ℂ)).re := by
  let M (i j : I) := K (s i + s j) (y i - y j)
  have hM (i j : I) : K (s i + s j) (y j - y i) = M i j := by
    rw [← h.even,neg_sub]
  have hS (i j : I) : M i j = M j i := by
    unfold M
    rw [← h.even,neg_sub,add_comm]
  constructor
  · have he : (∑ i, ∑ j, star (c i) * c j * (K (s i + s j) (y j - y i) : ℂ)).im =
        (∑ i, ∑ j, (c i).re * (c j).im * M i j) - ∑ i, ∑ j, (c i).im * (c j).re * M i j := by
      simp only [Complex.im_sum,← Finset.sum_sub_distrib,hM]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Complex.mul_im,Complex.mul_re]
      ring
    rw [he,sub_eq_zero,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hS]
    ring
  · have he : (∑ i, ∑ j, star (c i) * c j * (K (s i + s j) (y j - y i) : ℂ)).re =
        (∑ i, ∑ j, (c i).re * (c j).re * M i j) + ∑ i, ∑ j, (c i).im * (c j).im * M i j := by
      simp only [Complex.re_sum,← Finset.sum_add_distrib,hM]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Complex.mul_im,Complex.mul_re]
      ring
    rw [he]
    exact add_nonneg (h.positive I s y _ hs) (h.positive I s y _ hs)

/-- The delayed kernel, frozen at negative times. -/
def packet (K : ℝ → Plane → ℝ) (d t : ℝ) (y : Plane) (_ _ : Unit) : ℂ := (K (d + max t 0) y : ℂ)

theorem packet_value {t : ℝ} (ht : 0 ≤ t) (y : Plane) (a b : Unit) :
    packet K d t y a b = (K (d+t) y : ℂ) := by
  rw [packet,max_eq_left ht]

theorem packet_quadratic (t : ℝ) (y : Plane) :
    packetMatrixQuadratic (packet K d) (fun _ => 1) t y = (K (d + max t 0) y : ℂ) := by
  simp [packetMatrixQuadratic,packet]

theorem TimePositive.packet_positive (h : TimePositive K) (hd : 0 < d) :
    HasSpatialPacketPositivity (packet K d) := by
  intro I _ c s hs y g
  have hh := h.complex (fun i => d/2 + s i) y c fun i => by linarith [hs i]
  have he (i j : I) : packet K d (s i + s j) (y j - y i) (g i) (g j) =
      (K (d/2 + s i + (d/2 + s j)) (y j - y i) : ℂ) := by
    rw [packet_value (add_nonneg (hs i) (hs j))]
    congr 2
    ring
  simp only [he]
  exact hh

theorem TimePositive.continuous_delay (h : TimePositive K) (hd : 0 < d) :
    Continuous fun w : ℝ × Plane => K (d + max w.1 0) w.2 := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  have ho : IsOpen {w : ℝ × Plane | 0 < w.1} := isOpen_lt continuous_const continuous_fst
  have hw : (d + max w.1 0,w.2) ∈ {w : ℝ × Plane | 0 < w.1} :=
    add_pos_of_pos_of_nonneg hd (le_max_right _ _)
  exact ContinuousAt.comp (f := fun w : ℝ × Plane => (d + max w.1 0,w.2))
    (h.continuous.continuousAt (ho.mem_nhds hw)) (by fun_prop)

theorem TimePositive.packet_energies (h : TimePositive K) (hd : 0 < d) :
    HasSpatialPacketEnergies (packet K d) := by
  intro I _ c y g
  let Q (t : ℝ) : ℂ := ∑ i, ∑ j, star (c i) * c j * (K (d+t) (y j - y i) : ℂ)
  let F (t : ℝ) := (Q (max t 0)).re
  have hq (t : ℝ) (ht : 0 ≤ t) : (F t : ℂ) = Q t := by
    have hh := (h.complex (fun _ : I => (d+t)/2) y c fun _ => by positivity).1
    simp only [add_halves] at hh
    unfold F
    rw [max_eq_left ht]
    exact Complex.ext rfl hh.symm
  have hc : Continuous F := by
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.comp ?_))
    exact (h.continuous_delay hd).comp (continuous_id.prodMk continuous_const)
  obtain ⟨C,hC⟩ := h.bound d hd
  have hb (t : ℝ) : |F t| ≤ ∑ i, ∑ j, ‖star (c i) * c j‖ * C := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (hC _ (le_add_of_nonneg_right (le_max_right _ _)) _) (norm_nonneg _)
  have hH (k : ℕ) : HankelPositive fun n => F (n/(k:ℝ)) := by
    intro A _ m e n
    have hh := (h.complex (fun a : A × I => (d + n/k)/2 + m a.1/k) (fun a => y a.2)
      (fun a => (e a.1 : ℂ) * c a.2) fun a => by positivity).2
    convert hh using 1
    rw [Fintype.sum_prod_type,Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm,Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have ht : (0:ℝ) ≤ ((n + m a + m b : ℕ):ℝ)/k := by positivity
    unfold F Q
    rw [max_eq_left ht,← Complex.re_ofReal_mul,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : (d + n/k)/2 + m a/k + ((d + n/k)/2 + m b/k) =
        d + ((n + m a + m b : ℕ):ℝ)/k := by
      push_cast
      ring
    rw [he,star_mul',Complex.star_def,Complex.conj_ofReal]
    push_cast
    ring
  obtain ⟨ρ,_,hρ,_⟩ := NonzeroQFT.exists_laplaceExtension_of_meshMoments hc.continuousOn
    (fun k _ => (hH k).exists_hausdorff_measure ⟨_,fun _ => hb _⟩)
  refine ⟨ρ,fun t ht => ?_⟩
  simp only [packet_value ht]
  exact (hq t ht).symm.trans (congrArg Complex.ofReal (hρ t ht).symm)

/-- A positive measure of energies and momenta represents the kernel after any
positive delay. -/
theorem TimePositive.spectrum (h : TimePositive K) (hd : 0 < d) :
    ∃ ρ : FiniteMeasure EnergyPoint, (∀ᵐ q ∂ρ.toMeasure, 0 ≤ q.1) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ y, packetEnergyFourier ρ t y = (K (d+t) y : ℂ) := by
  have hc := Complex.continuous_ofReal.comp (h.continuous_delay hd)
  obtain ⟨C,hC⟩ := h.bound d hd
  obtain ⟨σ,hσ⟩ := exists_packetPowerFourier_of_spatialPacket
    (h.packet_positive hd) (h.packet_energies hd) (fun _ => 1)
    (by simpa only [packet_quadratic,Function.comp_def] using hc)
    ⟨C,fun t y => by
      rw [packet_quadratic,Complex.norm_real]
      exact hC _ (le_add_of_nonneg_right (le_max_right _ _)) _⟩
  have he (t : ℝ) (ht : 0 ≤ t) (y : Plane) : packetPowerFourier σ t y = (K (d+t) y : ℂ) := by
    rw [hσ t ht y,packet_quadratic,max_eq_left ht]
  have hs : ContinuousWithinAt (fun t => packetPowerFourier σ t 0) (Set.Ici 0) 0 := by
    have hz := hc.comp (continuous_id.prodMk (continuous_const (y := (0:Plane))))
    refine hz.continuousWithinAt.congr_of_mem (fun t ht => ?_) Set.self_mem_Ici
    simpa only [Function.comp_apply,id_eq,max_eq_left (Set.mem_Ici.mp ht)] using he t ht 0
  exact ⟨packetEnergyMeasure σ,ae_nonneg_packetEnergyMeasure σ,fun t ht y =>
    (packetEnergyFourier_packetEnergyMeasure σ hs t y).trans (he t ht y)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
