module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Mark.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose all chain prices before the frame expense, word bound or coefficient degree is specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C₀ q r H M M₀ δ K : ℝ}
    {a : Arm.Rate}

theorem Forward.mono (h : Forward ν M₀) (he : M₀ ≤ M) : Forward ν M := by
  refine ⟨h.1.trans he,?_⟩
  intro m hm f hf hu
  have hb := mul_le_mul_of_nonneg_right he
    (integral_nonneg (μ := (Stress.Fixed.Construction.freeCube m).toMeasure) (fun σ => abs_nonneg (f σ)))
  exact ⟨(h.2 m hm f hf hu).1.trans hb,fun n hn => ((h.2 m hm f hf hu).2 n hn).trans hb⟩

structure Setting (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : Book κ)
    (D A₀ C₀ q : ℝ) (a : Arm.Rate) where
  l : ℕ
  H : ℝ
  M₀ : ℝ
  M : ℝ
  M' : ℝ
  C : ℝ
  Z : ℝ
  β : ℝ
  L : ℝ
  G : ℝ
  ε : ℝ
  σ : ℝ
  δ : ℝ
  γ : ℝ
  height : 1 ≤ D
  fixed : 0 ≤ C₀
  budget : ∀ s, (b.scheme s).Bounded l H
  merge : Merge.Cost a.C
  replacement : Replace.Cost C
  positive : 0 < C
  forward : Forward ν M₀
  tuning : Mark.Tuning M₀ M H (Entry.limit D l) δ γ (γ*(8*D+1)*Entry.limit D l)
  source : H*Entry.limit D l ≤ M₀
  row : Physical.fee κ M₀ C₀ ≤ M
  gap : 1+(2*(2*C₀+1))*A₀ ≤ M
  leaf : 6*D ≤ M
  block : M*Scalar.entrance κ M ≤ M'
  reserve : Reserve q M' a L G ε β σ
  price : M*(Scalar.price κ M*δ) ≤ σ
  error : 1 ≤ Z
  left : Replace.loss l H C D + H*Entry.limit D l ≤ Z
  right : Replace.loss l H 1 D ≤ Z

private theorem tune (hD : 1 ≤ D) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hf : 1 ≤ M₀) (hm : M₀ ≤ M) (hg : 5 ≤ M)
    (hi : H*(3*K) ≤ M) (ho : H*(K*M₀) ≤ M) (hd : δ ∈ Set.Ioc 0 (1/2)) :
    ∃ γ, Mark.Tuning M₀ M H K δ γ (γ*(8*D+1)*K) := by
  let E := H*(4*K+(8*D+1)*K)
  let F := H*((K+(8*D+1)*K)*M₀)
  have he : 0 < E := by unfold E; positivity
  have hu : 0 < F := by unfold F; positivity
  let γ := min (1/2) (min (δ/E) (δ/F))
  have hp : 0 < γ :=
    lt_min (by norm_num) (lt_min (div_pos hd.1 he) (div_pos hd.1 hu))
  refine ⟨γ,hf,hm,hg,hH,hK,hi,ho,hd,⟨hp,min_le_left ..⟩,by positivity,?_,?_⟩
  · refine le_trans ?_ ((le_div_iff₀ he).mp
      ((min_le_right ..).trans (min_le_left ..) : γ ≤ δ/E))
    unfold E
    exact le_of_eq (by ring)
  refine le_trans ?_ ((le_div_iff₀ hu).mp
    ((min_le_right ..).trans (min_le_right ..) : γ ≤ δ/F))
  unfold F
  exact le_of_eq (by ring)

theorem setting (hν : IsFreeBoundaryState betaChi ν) (b : Book κ) {A₀ : ℝ}
    (hD : 1 ≤ D) (hC : 0 ≤ C₀) (hq : 0 < q) (hr : q < r) (hr' : r ≤ 1) :
    ∃ a : Arm.Rate, a.r = r ∧ Nonempty (Setting ν b D A₀ C₀ q a) := by
  obtain ⟨l,H₀,hh⟩ := Cut.scheme_bound b.base b.inner b.outer
  let H := max 1 H₀
  have hH : 1 ≤ H := le_max_left ..
  have hb (s) : (b.scheme s).Bounded l H := by
    intro i j hj
    exact ⟨fun v => ((hh s i j hj).inside v).mono le_rfl (le_max_right ..),
      fun v => ((hh s i j hj).outside v).mono le_rfl (le_max_right ..)⟩
  let K := Entry.limit D l
  have hK : 1 ≤ K := Entry.limit_one hD
  obtain ⟨F,hF⟩ := make_forward hν
  let M₀ := max F (H*K)
  have h₀ : Forward ν M₀ := hF.mono (le_max_left ..)
  let M := max (max (max M₀ 5) (max (H*(3*K)) (H*(K*M₀))))
    (max (Physical.fee κ M₀ C₀) (max (1+(2*(2*C₀+1))*A₀) (6*D)))
  have hm : M₀ ≤ M := ((le_max_left ..).trans (le_max_left ..)).trans (le_max_left ..)
  have hM := h₀.1.trans hm
  let M' := M*Scalar.entrance κ M
  obtain ⟨V,hV,hv⟩ := Merge.cost
  obtain ⟨a,ha,hv',L,G,ε,β,σ,hp⟩ := Reserve.choose hq hr hr'
    (show 1 ≤ M' from one_le_mul_of_one_le_of_one_le hM (Scalar.entrance_ge _ hM)) hV
  let δ := min (1/2) (σ/(M*Scalar.price κ M))
  have hh' := mul_pos (one_pos.trans_le hM) (Scalar.price_pos κ (zero_le_one.trans hM))
  have hd : δ ∈ Set.Ioc 0 (1/2) :=
    ⟨lt_min (by norm_num) (div_pos hp.small hh'),min_le_left ..⟩
  have hδ : M*(Scalar.price κ M*δ) ≤ σ := by
    rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ hh').mp (min_le_right ..)
  obtain ⟨γ,hγ⟩ := tune hD hH hK h₀.1 hm
    (((le_max_right ..).trans (le_max_left ..)).trans (le_max_left ..))
    (((le_max_left ..).trans (le_max_right ..)).trans (le_max_left ..))
    (((le_max_right ..).trans (le_max_right ..)).trans (le_max_left ..)) hd
  obtain ⟨C,hc,hc'⟩ := Replace.cost
  let Z := max 1 (max (Replace.loss l H C D + H*K) (Replace.loss l H 1 D))
  exact ⟨a,ha,⟨⟨l,H,M₀,M,M',C,Z,β,L,G,ε,σ,δ,γ,hD,hC,hb,hv' ▸ hv,hc',hc,h₀,hγ,
    le_max_right ..,(le_max_left ..).trans (le_max_right ..),
    ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..),
    ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..),le_rfl,hp,hδ,
    le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..)⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
