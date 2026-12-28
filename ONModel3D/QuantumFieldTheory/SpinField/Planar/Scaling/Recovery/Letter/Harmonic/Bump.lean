module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Raw

/-! Pass from an integrated Gaussian letter table to a finite
trigonometric one without changing the tests or the alphabet.
The same replacement works in every local free reference. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic

open MeasureTheory Filter NonGaussian Critical
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root Scaling.Equator.Window
open Quantize (Plan)
open Layer.Band (domain)
open Piece (Heights Row)
open Change (free)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η K ε : ℝ}

theorem close {q r : ℕ} {m t d : ℝ} {f : Row q r → RealTest}
    {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (P : Plan H (volume : Measure (Heights q))) (hν : IsFreeBoundaryState betaChi ν)
    (hm : 0 < m) (hf : Bump.Shape t f) (hd : 0 < d) :
    ∃ (l : ℕ) (s : ℝ), 0 < l ∧ 0 < s ∧ ∀ (c : Site) (L : ℕ) (V : Finset Site),
      (Bump.reader ν c L f (rule (Bump.channel P r m) l s)
        (continuous _ _ _)).Close
        ((Bump.window ν c L f).sensor P (Piece.continuous_table q r m).measurable) V d := by
  let N := (Fintype.card (Row q r × Fin 2) : ℝ)
  have hp : 0 < 1+N := by unfold N; positivity
  let a := d/(1+N)
  have ha : 0 < a := div_pos hd hp
  have hs := Tag.bump_stable P r hm
  obtain ⟨l,s,hl,ht,h⟩ := approximate (Bump.channel P r m) hs.nonneg hs.bound ha
  refine ⟨l,s,hl,ht,?_⟩
  intro c L V v _ i hi
  let X := Bump.raw ν c L f i
  let R := Bump.channel P r m
  let μ := (free c L v).toMeasure
  let T := Bump.reader ν c L f (rule R l s) (continuous _ _ _)
  let Q := (Bump.window ν c L f).sensor P (Piece.continuous_table q r m).measurable
  have he (σ : Ω) : Q.read σ i = R (X σ) := by
    unfold R X Bump.channel
    rw [Bump.normalize]
    rfl
  have hu : Integrable (fun σ => ‖X σ‖) μ :=
    (Bump.raw_continuous ν c L f i).norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  refine (integral_mono ((T.distance_test Q i).integrable μ)
    ((hc.add hu).const_mul a) ?_).trans ?_
  · intro σ
    change T.distance Q i σ ≤ a * (1 + ‖X σ‖)
    rw [Sensor.distance,he]
    exact h (X σ)
  rw [integral_const_mul,integral_add' hc hu]
  have hh : (∫ _ : Ω, (1:ℝ) ∂μ) = 1 := by simp
  rw [hh]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Bump.raw_moment hν hf hi c L))
    ha.le).trans_eq (div_mul_cancel₀ _ hp.ne')

theorem select (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ s, Charge.Regular (boxSum ν) (3/2 + η) K s)
    (hA : Ramp.Shell.Average ν) (hε : 0 < ε) :
    ∃ (q r : ℕ) (m : ℝ) (S : Finset (Heights q))
      (P : Plan ↥S (volume : Measure (Heights q))) (t : ℝ) (f : Row q r → RealTest)
      (l : ℕ) (s d : ℝ),
      0 < q ∧ 0 < r ∧ 0 < m ∧ 0 < t ∧ Bump.Shape t f ∧ 0 < l ∧ 0 < s ∧ 0 < d ∧
      ∀ᶠ L : ℕ in atTop, ∀ (c : Site) (n : ℕ), 4 ≤ n →
      ∀ Q : Sensor (P.Alphabet (Row q r × Fin 2)) c L,
        Q.Close (Bump.reader ν c L f (rule (Bump.channel P r m) l s)
          (continuous _ _ _)) (domain n) d → Q.Small n (domain n) ε := by
  obtain ⟨q,r,m,S,P,t,f,d,hq,hr,hm,hp,hf,hd,h⟩ :=
    Bump.stable hν ht hη hK hg hA hε
  obtain ⟨l,s,hl,hs,he⟩ := close P hν hm hf (half_pos hd)
  refine ⟨q,r,m,S,P,t,f,l,s,d/2,hq,hr,hm,hp,hf,hl,hs,half_pos hd,?_⟩
  filter_upwards [h] with L hL c n hn Q hQ
  apply hL c n hn Q
  simpa only [add_halves] using hQ.triangle (he c L (domain n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic
