module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.InsertionInput
public import NonzeroQFT.HankelSeparatedBall

/-! A fixed order separated estimate bounds the norm of every
nearby smearing, including its mirror copy. A single radius controls
both the support condition and the norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Metric Set
open scoped Topology InnerProductSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply IsUnitBumpAt
    exists_separatedConfigRegion_ball shiftProbe)

variable {N : ℕ+} {M : MomentFamily N} {i : Fin 3} {μ : FieldLaw N} {k : ℕ}

theorem recenter {f : RealTest} {x y : Point 2} {r s : ℝ}
    (hf : IsUnitBumpAt f x r) (h : dist x y + r ≤ s) : IsUnitBumpAt f y s := by
  refine ⟨hf.nonneg,hf.mass,fun z hz => mem_closedBall.mpr ?_⟩
  linarith [dist_triangle z x y,mem_closedBall.mp (hf.support hz)]

theorem mirrorPair_injective {x : Config 2 k} (hx : Function.Injective x)
    (hp : ∀ j, 0 < x j i) : Function.Injective (mirrorPair i x x) := by
  rw [mirrorPair,Fin.append_injective_iff]
  refine ⟨(coordinateFieldMirror i).reflect.injective.comp hx,hx,fun a b he => ?_⟩
  have he' := congrFun he i
  simp only [coordinateFieldMirror_reflect_apply,ite_true] at he'
  linarith only [he',hp a,hp b]

variable (h : Reflected M (coordinateFieldMirror i))

theorem smearing_bound (hm : RepresentsMoments μ M) (hb : JointSeparatedBound μ)
    (x : Config 2 k) (hx : Function.Injective x) (hp : ∀ j, 0 < x j i) :
    ∃ r > (0:ℝ), ∃ C ≥ (0:ℝ), (∀ j, r < x j i) ∧
      ∀ (a : Fin k → Fin N) (f : Fin k → RealTest),
        (∀ j, IsUnitBumpAt (f j) (x j) r) → ‖smearing h a f‖ ≤ C := by
  let y := mirrorPair i x x
  obtain ⟨η,hη,_,δ,hδ,hy⟩ := exists_separatedConfigRegion_ball y (mirrorPair_injective hx hp)
  have hs := (hy y (fun j => by simpa using hη.le)).2
  obtain ⟨C,hC,H⟩ := hb (k+k) (δ/2) (half_pos hδ)
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j, r < x j i :=
    (eventually_all.mpr fun j => eventually_lt_nhds (hp j)).filter_mono nhdsWithin_le_nhds
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ/4 :=
    (eventually_lt_nhds (by positivity : 0 < δ/4)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr',hrδ,hrx⟩ := (hpos.and (hr.and he)).exists
  refine ⟨r,hr',Real.sqrt C,Real.sqrt_nonneg _,hrx,?_⟩
  intro a f hf
  have hF : ∀ j, IsUnitBumpAt (mirrorTest i f f j) (y j) r := by
    simpa only [max_self] using mirrorTest_bumps hf hf i
  have hsep (u v : Fin (k+k)) (hne : u ≠ v) (p q : Point 2)
      (hp' : mirrorTest i f f u p ≠ 0) (hq' : mirrorTest i f f v q ≠ 0) :
      δ/2 ≤ dist p q := by
    have hup := mem_closedBall.mp ((hF u).support hp')
    rw [dist_comm] at hup
    linarith [mem_closedBall.mp ((hF v).support hq'),hs u v hne,dist_triangle4 (y u) p q (y v)]
  have hbnd := H (Fin.append a a) (mirrorTest i f f) (fun j => (hF j).hasCompactSupport)
    (fun j => (hF j).nonneg) (fun j => (hF j).mass) hsep
  have hsupp := positive_support hr'.le hrx hf
  apply (Real.le_sqrt (norm_nonneg _) hC.le).2
  have hgram := congrArg norm (smearing_gram h a a hsupp hsupp)
  simp only [moment_product hm,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    Complex.norm_real,Real.norm_eq_abs,abs_norm] at hgram
  exact hgram.trans_le hbnd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
