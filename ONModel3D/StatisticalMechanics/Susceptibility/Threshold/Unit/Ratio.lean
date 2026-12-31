module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Transfer
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Upper
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Close

/-! At each physical multiple, squeeze the upper bound with shells
approaching from below. The matching exterior pairings recover the full
norm, so all radii use the same unit vector and the same lattice mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction Planar.Scaling Planar.Scaling.Thermal
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Eigen)
open NonGaussian (betaChi)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system primary_dimension)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open Angular.Lattice (DoubleAngle)
open Bond (Observable width)
open Bond.Single (action)
open Bond.Single.Barrier.Compact (StrongOn)
open Bond.Single.Barrier.Compact.Variable (source)
open Bond.Single.History.Moment (DX)
open Dose.Leg (Geometry)
open Dose.Neutral.Replica (Square)
open Dose.Recovery (candidate)
open Wall.Read (space Realization)
open Wall.Read.Word.Variable (Reader)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X : ℕ → Observable} {p : Ultrafilter ℕ} {ρ M e Δ : ℝ}

theorem power_upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (ha : Compact.Input ν p u r X ρ M) {sc : Scales Q Δ} {x : space Q Δ}
    (hn : ‖x‖ = 1) (hw : ∀ s : Spacing, Reader ν hS f h.pos p sc s X (s.val^(-e) • x))
    (t : Spacing) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ i in p, DX ν (X i) (width t.val (u i)) / DX ν (X i) (width 1 (u i)) ≤
      t.val^(-e) + δ := by
  have ht : 0 < t.val := t.property
  have hl : Tendsto (fun b : ℝ => b^(-e)) (𝓝[<] t.val) (𝓝 (t.val^(-e))) :=
    (Real.continuousAt_rpow_const _ _ (.inl ht.ne')).continuousWithinAt
  have h₁ : ∀ᶠ b : ℝ in 𝓝[<] t.val, 3*t.val/4 < b :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by linarith only [ht]))
  have h₂ : ∀ᶠ b : ℝ in 𝓝[<] t.val, b < t.val := self_mem_nhdsWithin
  obtain ⟨b,hb,hb',hb''⟩ := (h₁.and (h₂.and
    (hl.eventually_lt_const (lt_add_of_pos_right _ (half_pos hd))))).exists
  let s : Spacing := ⟨b,show 0 < b by linarith only [ht,hb]⟩
  filter_upwards [upper hν hS hf h hk ha (s := s) (t := t) hb hb' (hw s) (half_pos hd)]
    with i hi
  rw [norm_smul_of_nonneg (Real.rpow_nonneg s.property.le _),hn,mul_one] at hi
  exact hi.trans ((add_le_add_left hb''.le _).trans_eq (by ring))

variable {v : Bond.Magnetic Q} {x : space Q (dimension f Q)}

theorem strong (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (ha : Compact.Input ν p u r X ρ M) (hx : Realization Q (dimension f Q) ρ v x)
    (hv : StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v)
    (he : Eigen (magneticExtension (normalizedKernel Q)) (dimension f Q) e x)
    (s : Spacing) :
    StrongOn hS f h.pos p (fun i => prediction ν s.val (u i) (X i))
      (s.val^(-e) • action sc s v) := by
  have hR := reader hν hS hf hQ h hk sc ha hx hv he
  obtain ⟨w,hw,hy,hn⟩ := hR s
  rw [norm_smul_of_nonneg (Real.rpow_nonneg s.property.le _),hx.radial,mul_one] at hn
  have hub := power_upper hν hS hf h hk ha hx.radial hR s
  rw [hn] at hub
  have hc := close hν hS h hk sc hw hub
  rwa [transfer hν hS hf hQ h hk sc ha hx hw hy,map_smul] at hc

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3)
    (ha : Compact.Input ν p u r X ρ M)
    (hs : ∀ᶠ i in p, Scalar (X i))
    (hc : ∀ᶠ i in p, ∫ σ, X i σ ∂ν.toMeasure = 0)
    (hSign : ∀ᶠ i in p, ∀ B : DoubleAngle, Square B → Infrared.Moving.Copy.pair ν (X i) B ≤ 0)

include hν hS hf hQ h hk hρ hr ha hs hc hSign

theorem spheres (g : Geometry (normalizedKernel Q) (dimension f Q))
    (sc : Scales Q (dimension f Q)) :
    candidate f Q ≤ ρ ∧ ∃ v : Bond.Magnetic Q,
      Realization Q (dimension f Q) ρ v (epsilon g (candidate f Q)) ∧
      ∀ s : Spacing, StrongOn hS f h.pos p (fun i => prediction ν s.val (u i) (X i))
        (s.val^(-candidate f Q) • action sc s v) := by
  obtain ⟨hle,v,hx,hv⟩ := identify hν hS hf hQ h hk hρ hr ha hs hc hSign g
  obtain ⟨he,_,hf',_⟩ := Primary.standard hν hS hf hQ
  exact ⟨hle,v,hx,strong hν hS hf hQ h hk sc ha hx hv (epsilon_eigen g (one_pos.trans_le he) hf')⟩

theorem ratio (a : ℝ) (hpos : 0 < a) :
    Tendsto (fun i => DX ν (X i) (width a (u i)) / DX ν (X i) (width 1 (u i)))
      (p : Filter ℕ) (𝓝 (a^(-candidate f Q))) := by
  have g := (primary_system hν hS hf hQ).geometry
  have sc := (primary_dimension hν hS hf hQ).1
  obtain ⟨_,v,hv,hw⟩ := spheres hν hS hf hQ h hk hρ hr ha hs hc hSign g sc
  have ht := (hw ⟨a,hpos⟩).norm h.limit.1 hk
  rw [norm_smul_of_nonneg (Real.rpow_nonneg hpos.le _),LinearIsometry.norm_map,hv.norm,mul_one] at ht
  exact ht.congr fun i => prediction_norm ν a (u i) (X i)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
