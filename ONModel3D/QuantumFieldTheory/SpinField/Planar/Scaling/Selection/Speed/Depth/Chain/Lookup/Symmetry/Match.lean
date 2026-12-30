module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Match
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Together

/-! A fixed restart prefix matches the moving chain, including the
ideal report at its endpoint. This also identifies the table limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Meet.Restart
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A J : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d : ℝ} (h : Tag.Fits ν ε f R e d)
    (ψ : RealTest) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z : ℝ)
    (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits))

section Prefix

variable [Fintype J] {S : LatticeFamily} {m : ℕ} {h ψ freq g z D}
    {δ τ t : ℝ} {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {hψ : Stair.Interior ψ}

theorem fixed_match (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D) {l : Filter ℕ}
    (ha : ∀ i : ℕ, ∀ᶠ L in l, Tag.Ready ν (1/2) 2 g m z t ((combine m)^[i] L))
    (k : ℕ) : ∀ᶠ L in l,
    Tag.Match ν (min d (min τ δ)) (row h ψ freq g m z D L k)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) L)) := by
  filter_upwards [(eventually_all_finset (Finset.range (k+1))).mpr fun i _ => ha i] with L hL
  let P (i : ℕ) := i ≤ k
  have hP (i : ℕ) (hi : P i) : accepted ν g m z t L i := by
    rw [accepted, Chain.radius_iterate]
    exact hL i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  let K := Lookup.update ψ f g m z D
  let U := Tag.ideal ν ψ f R h.continuous e freq
  have hread (σ : SpinConfiguration 2) (i : ℕ) (hi : i ≤ k+1) :
      (Lookup.masked hν hS h hψ P freq g m z D L i).read σ = (Tree.push K)^[i] ((U L).read σ) := by
    induction i with
    | zero => simp only [Lookup.masked, report, Tagged.original hν hS h hψ, Function.iterate_zero_apply, U]
    | succ i ih =>
      have hp : P i := Nat.le_of_succ_le_succ hi
      simp only [Lookup.masked, report, hp, ↓reduceIte, Lookup.rule, Function.iterate_succ_apply']
      exact congrArg (Tree.push K) (ih (Nat.le_succ_of_le hp))
  refine Tagged.comparison U _ _ ((Tag.extent_eq m L k).trans (Chain.radius_iterate m L (k+1)).symm)
    (fun σ => ?_) (u.calibrated L P hP (k+1)).2
  rw [row, Tree.iterate_read]
  exact (hread σ (k+1) le_rfl).symm

end Prefix

variable {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2} {c : Spacing}

theorem matched (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hψ : Stair.Interior ψ)
    (hm : ∀ n : ℕ, ∀ᶠ L in joint hν S p μ c,
      Tag.Match ν d (row h ψ freq g m z D L n)
        (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L))) :
    Matched hν hS p μ c (K := Lookup.channel ψ f g m z D) (Lookup.interior ψ f g m z D) (Tagged.tight h freq hψ) d := by
  intro j _
  refine Eventually.of_forall fun n => ?_
  filter_upwards [hm n] with L hL
  dsimp only
  rw [Lookup.rule,Tagged.original hν hS h hψ,Tagged.original hν hS h hψ]
  exact hL.localAll _

variable [MeasurableSingletonClass A]

theorem limit {F : Filter ℕ} [F.NeBot] (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hψ : Stair.Interior ψ)
    (hv : Tendsto (fun L => law ν S (boxUnit hν) (Meet.Restart.mesh L)) F (𝓝 μ))
    (hv' : Tendsto (fun L => law ν S (boxUnit hν) (Meet.Restart.mesh (combine m L))) F (𝓝 μ))
    (ha : Adjacent h ψ freq g m z D F) :
    let K := Lookup.channel ψ f g m z D
    ∃ T : Table (A × Tag.Bits), ∀ V x,
      Tendsto (fun n => entries (K.push^[n] ((Tagged.reader h ψ freq).sensor.draw μ)) V x)
        atTop (𝓝 (T V x)) := by
  intro K
  refine Samples.converge (K := K) (Lookup.interior ψ f g m z D)
    (Tagged.samples h hν hS hψ (L := id) hv) (Tagged.samples h hν hS hψ (L := combine m) hv')
    Tagged.summable_allowance ?_
  simp only [K,Lookup.rule]
  exact ha


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry
