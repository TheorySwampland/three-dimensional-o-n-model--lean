module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Crop.Rigid

/-! The two-window estimate for the true stationary Gaussian net, both for a fixed pitch and on the common report schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction (Kernel)
open Mesh.Root (Nets)
open Displacement



variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {M : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} {W : Grid.Window} {k : ℕ}
    {α κ A D β P : ℝ} {l : Filter (ℝ × ℕ)}

theorem Regime.pair_of_uniform (s : Regime l) (hl : Chain.Marked.Slow l α κ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hk : 4 ≤ (k:ℝ)) (hp : Parameters α κ) (hA : 1 < A) (hkA : κ * A * 3 < 1)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ T ≥ b, Rotation.Control ν R T)
    (hr : Nets.Planes ν α) (hβ : 0 < β) (hP : 0 < P)
    (hu : Mesh.Root.Block.Uniform ν W k D β P) :
    PairTail ν z W (Grid.heights k D) k A l := by
  have hA' := zero_lt_one.trans hA
  apply s.pairTail hA'.le
  intro u
  obtain ⟨R⟩ := Local.exists_region u
  obtain ⟨d,hd,hR,hU,hX,hY⟩ := Annulus.radius_exists R
  obtain ⟨C,hC,hm⟩ := Price.motion_bound u (Price.span_one hd)
  obtain ⟨a,B,ha,hB,hb⟩ := Probe.marked_bounds hν hS h.convergence W k u
  have hav := Chain.Marked.available s hp hl W hk hc hr hν hS h hA' hkA ha B u hd.le
  refine ⟨R, β, Price.totalCost k u a B d C P, 35, hβ,
    Price.totalCost_pos k u ha hB hd hC hP, ?_⟩
  filter_upwards [s.ready hA'.le R, s.lattice.eventually hb, hav,
    Annulus.supply s hk hA' hu] with t hs ht hv hz
  obtain ⟨hlarge,N,hk',hD',hℓ,hcomp,he⟩ := hz
  subst k D
  refine Annulus.pair hs.toScale hν hℓ ?_
  intro x hx y hy w hw
  let F : Annulus.Frame := ⟨N,false,w,W,ν,z,u,R,t.2,t.1,A,t.1^4,d,x,y,
    Annulus.charge P β (depth A t.1)⟩
  have hf : F.Valid := ⟨hν,hs,hlarge,hℓ,hcomp,hw,hx,hy,hd,hR,hU,
    (Annulus.charge_pos hP hs.depth β).le,he⟩
  have hd' : F.PriceData a B C := ⟨hf,hX x hx,hY y hy,ha,hB,hC,hm,
    fun η => ht t.1 hs.spacing hf.small x hx y hy N rfl false (Nets.replaceHeight false w η)
      ((d+4)/t.1)⟩
  have hg := hf.rigid rfl hv ha hB hd'.bounded hd'.center
  exact fun hi => hd'.cost hg hi (β := β) hP rfl

theorem coarse_of_uniform
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hk : 4 ≤ (k:ℝ)) (hp : Parameters α κ) (hA : 1 < A) (hkA : κ * A * 3 < 1)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ T ≥ b, Rotation.Control ν R T)
    (hr : Nets.Planes ν α) (hβ : 0 < β) (hP : 0 < P)
    (hu : Mesh.Root.Block.Uniform ν W k D β P) :
    CoarseTail ν z W (Grid.heights k D) k A :=
  (regime_successive.pair_of_uniform (Chain.Marked.slow_successive hp)
    hν hS h hk hp hA hkA hc hr hβ hP hu).coarse hν hS hk (zero_le_one.trans hA.le)

theorem tail_of_uniform
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hk : 4 ≤ (k:ℝ)) (hp : Parameters α κ) (hA : 1 < A) (hkA : κ * A * 3 < 1)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ T ≥ b, Rotation.Control ν R T)
    (hr : Nets.Planes ν α) (hβ : 0 < β) (hP : 0 < P)
    (hu : Mesh.Root.Block.Uniform ν W k D β P) :
    Tail ν z W (Grid.heights k D) k A (reportScale α κ) := by
  have hh := reportScale_bound hp.alpha hp.kappa
  have ht : Tendsto (reportScale α κ) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh.tendsto_zero, hh.positive⟩
  exact ((regime_along ht hp.length).pair_of_uniform (Chain.Marked.slow_along α κ)
    hν hS h hk hp hA hkA hc hr hβ hP hu).tail hν hS hk (zero_le_one.trans hA.le) ht hp.length

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
