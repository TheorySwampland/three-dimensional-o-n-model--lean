module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Visit

/-! Two adjacent restart depths represented on the same terminal
magnetic field. Both realizations use the original spin state,
the original filter and the same exact terminal lattice width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart

open MeasureTheory StatisticalMechanics Filter Critical Critical.Interaction NonGaussian Scaling
open Layer.Match Layer.Band
open Layer.Band.Tree (combine extent one)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open UniqueCFT.Report (Law)
open Piece (Row)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest}
    {μ : FieldLaw 2} {Δ : ℝ} {l : Filter ℕ} {m : ℕ}
    {A : Type} [Fintype A] [MeasurableSpace A] {q r : ℕ} {f : Row q r → RealTest}
    {R : Tag.Vector (Row q r) → Law A} {e : Tag.Gain} {ε d : ℝ}
    (h : Tag.Fits ν ε f R e d) (freq : ℝ)
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))

theorem initial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hψ : Stair.Interior ψ) (L : ℕ → ℕ) (l : Filter ℕ) (b : Fin 2) :
    ∃ X : Sphere.Row, Sphere.Visit ν S l L
      (fun k => Tag.average (Tag.ideal ν ψ f R h.continuous e freq (L k)) b) X := by
  let X : Sphere.Row := {
    index := Fin 1
    color := fun _ => b
    test := fun _ => ψ
    rule := fun y => e.val * Real.sin (freq * y 0)
    continuous := continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_apply _))) }
  have hx : X.localCell := ⟨fun _ => compact hψ,fun _ => hψ⟩
  have hb : X.bounded := fun ω => (e.signal_le _).trans (by linarith only [e.lt])
  have ha (k) := Tag.ideal_calibrated ν ψ f R h.continuous e freq (L k)
  refine ⟨X,visit_of_origin hν hS hx hb
    (fun k => ((ha k).aligned.vector.continuous b).measurable) ?_⟩
  refine tendsto_const_nhds.congr fun k => ?_
  have he (σ : Ω) : Tag.average (Tag.ideal ν ψ f R h.continuous e freq (L k)) b σ =
      X.apply (Sphere.sample ν S (L k) σ) := by
    rw [(ha k).average]
    have hu := Stair.field_raw ν hS hψ (L k) 0 b σ
    have hz : shift (center 0 (L k) 0) σ = σ := by
      funext x
      simp only [shift,center,smul_zero,zero_add]
    rw [Pack.origin,Stair.field,hz] at hu
    exact congrArg (fun u => e.val * Real.sin (freq * u)) hu
  simp only [he,sub_self,sq,zero_mul,integral_zero]

theorem adjacent (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hd : Scales μ Δ)
    (ht : Tendsto id l atTop)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S p) (Bump.mesh k)) l (𝓝 μ))
    (hψ : Stair.Interior ψ) (n : ℕ) (b : Fin 2) :
    let P := Tag.ideal ν ψ f R h.continuous e freq
    let D := fun k => combine (extent m n) (combine m k)
    ∃ X Y : Sphere.Row,
      Sphere.Visit ν S l D
        (fun k => Tag.average (Tree.iterate K (one (P k) m K).output n).output b) X ∧
      Sphere.Visit ν S l D
        (fun k => Tag.average (Tree.iterate K (P (combine m k)) n).output b) Y := by
  intro P D
  obtain ⟨X,hX⟩ := visit h freq K hν hS hp hμ hd ht hl hψ (n+1) b
  have hv := Letter.Unit.continued hν hS hp hμ hd ht hl m 1
  have hb := tendsto_comap_iff.mp (tendsto_inf.mp hv.2).2
  obtain ⟨Y,hY⟩ := visit h freq K hν hS hp hμ hd hv.1 hb hψ n b
  refine ⟨X,Y,?_,hY⟩
  have he : (fun k => combine (extent m (n+1)) (id k)) = D := by
    funext k
    change combine (extent m (n+1)) k = combine (extent m n) (combine m k)
    rw [Tag.extent_eq,Tag.extent_eq,Function.iterate_succ_apply _ (n+1)]
  have hf : (fun k => Tag.average (Tree.iterate K (P (id k)) (n+1)).output b) =
      (fun k => Tag.average (Tree.iterate K (one (P k) m K).output n).output b) := by
    funext k σ
    rw [Tag.average,Tag.average,Tree.iterate_read,Tree.iterate_read,Function.iterate_succ_apply _ (n+1)]
    rfl
  exact he ▸ hf ▸ hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
