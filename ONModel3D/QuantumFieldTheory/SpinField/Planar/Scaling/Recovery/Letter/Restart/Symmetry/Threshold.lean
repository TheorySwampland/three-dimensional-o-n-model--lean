module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Resolution

/-! A uniform transition width works for all admissible smooth
profiles. In particular the cutoff may be averaged over signed
coordinate permutations without changing the local error budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open MeasureTheory StatisticalMechanics Filter NonGaussian Critical
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root
open Quantize (Plan)
open Piece (Row Heights)
open Letter.Window (Near)
open Layer.Band (domain)
open Change (free factor)
open Metric
local notation "Ω" => SpinConfiguration 2


open Block (width)

variable {ν : ProbabilityMeasure Ω} {q r : ℕ} {t ε : ℝ}

theorem threshold (hν : IsFreeBoundaryState betaChi ν)
    (hq : 0 < q) (hr : 0 < r) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ 3*t < Bump.radius q r ∧ ∀ {f : Row q r → RealTest}, Bump.Shape t f →
      ∀ᶠ L : ℕ in atTop, ∀ (c v : Site), ∀ i ∈ move v (box 3),
        (∫ σ, ‖Piece.read ν c L q r i σ - Bump.read ν c L f i σ‖
          ∂(free c L v).toMeasure) ≤ ε := by
  let N : ℝ := Fintype.card (Row q r × Fin 2)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  let d := ε / (N+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨t,ht,hR,he⟩ := Bump.margin (Bump.radius_pos hq hr) hd
  refine ⟨t,ht,hR,?_⟩
  intro f hf
  have hg : Tendsto (fun L : ℕ => t * (width L : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (show Tendsto width atTop atTop from tendsto_atTop_mono
        (fun L => show L ≤ width L by unfold width; omega) tendsto_id)).const_mul_atTop ht
  filter_upwards [hg.eventually (eventually_ge_atTop 1)] with L hL
  intro c v i hi
  let μ := (free c L v).toMeasure
  let F := fun σ => Piece.read ν c L q r i σ - Bump.read ν c L f i σ
  have hc : Continuous F :=
    (Piece.continuous_read ν c L q r i).sub (Bump.continuous_read ν c L f i)
  have hu (j : Row q r × Fin 2) (_ : j ∈ Finset.univ) : Integrable (fun σ => |F σ j|) μ :=
    ((continuous_apply j).comp hc).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono (hc.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_finsetSum _ hu) ?_).trans ?_
  · intro σ
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun k => |F σ k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  rw [integral_finsetSum _ hu]
  refine (Finset.sum_le_card_nsmul _ _ d (fun k _ =>
    Bump.scalar hν hq hr ht hR hf he hL hi c k)).trans ?_
  rw [Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show N ≤ N+1 from le_add_of_nonneg_right zero_le_one)
    hd.le).trans_eq (mul_div_cancel₀ _ (by positivity : N+1 ≠ 0))

theorem resolved (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {η K : ℝ} (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ s, Charge.Regular (boxSum ν) (3/2 + η) K s)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) (hε : 0 < ε) :
    ∃ (q r : ℕ) (m t R d δ : ℝ),
      0 < q ∧ 0 < r ∧ 0 < m ∧ 0 < t ∧ 3*t < Bump.radius q r ∧ 0 < R ∧ 0 < d ∧ 0 < δ ∧
      ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
        (P : Plan H (volume : Measure (Heights q))), P.Accurate R d →
        ∀ {f : Row q r → RealTest}, Bump.Shape t f →
        ∀ᶠ L : ℕ in atTop, ∀ (c : Site) (n : ℕ), 4 ≤ n →
        ∀ Q : Sensor (P.Alphabet (Row q r × Fin 2)) c L,
          Q.Close ((Bump.window ν c L f).sensor P (Piece.continuous_table q r m).measurable)
            (domain n) δ → Q.Small n (domain n) ε := by
  obtain ⟨q,r,m,R,d,δ,hq,hr,hm,hR,hd,hδ,h⟩ := calibrate hν ht hη hK hg hA hε
  have hp := Piece.slope_pos q r hm
  obtain ⟨t,ht,hR',hb⟩ := threshold hν hq hr (div_pos (half_pos hδ) hp)
  refine ⟨q,r,m,t,R,d,δ/2,hq,hr,hm,ht,hR',hR,hd,half_pos hδ,?_⟩
  intro H _ _ _ P hP f hf
  filter_upwards [h P hP,hb hf] with L hl hu
  intro c n hn Q hQ
  apply hl c n hn Q
  have hx := Piece.law_close (V := domain n) P hm (Bump.window ν c L f) (Piece.window ν c L q r)
    (δ := δ / 2 / Piece.slope q r m) fun v _ i hi =>
      ⟨((Piece.continuous_read ν c L q r i).sub
        (Bump.continuous_read ν c L f i)).norm.integrable_of_hasCompactSupport (.of_compactSpace _),
        hu c v i hi⟩
  rw [mul_div_cancel₀ _ hp.ne'] at hx
  simpa only [add_halves] using hQ.triangle hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
