module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Maximum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Primary

/-! Choose the actual pair table before supplying its divergence spectrum.
The transfer and the signal bound then refer to the same physical reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Critical.Interaction NonGaussian Filter Set Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (signal)
open Discrete.Change.Coarse (trajectory)
open Peak.Wall (Template Table)
open Peak.Curvature (Signal)
open Selection.Speed (spacing)
open Equator.Quiet (centres width)
open scoped Topology

universe u

variable {ν : Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {M : ℕ → ℝ → ℝ} {T w : ℕ → ℝ} {D : ℝ}
    {E : FieldLaw 2 → Type*} [∀ Q, NormedAddCommGroup (E Q)]
    [∀ Q, InnerProductSpace ℂ (E Q)] [∀ Q, CompleteSpace (E Q)]
    {N : ∀ Q, ℝ → Network (E Q)} {Y : ∀ Q, ℝ → (ℝ → ℝ) → E Q}

local notation "F" => centres (law ν S (probeUnit ν S p) ∘ spacing) M T (width D)

/-- On a table selected by the free state, it suffices to realize the divergence spectrum
of its response on quiet laws. The magnetic word input uses the same network. -/
theorem physical_quiet_subset (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hb : Equator.Quiet.Bounded M) (ht : Window.Transport M T w D)
    (hm : ∀ Q ∈ F, Windows (axialSpectrum Q) (N Q) (Y Q))
    (hw : ∀ Q ∈ F, Windows (axialSpectrum Q) (N Q) (Y Q) →
      ∀ q : ℝ, 1 < q → q < 3/2 → 0 < line Q 1 →
        (∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q)) → Q ∈ primaryLaws ν S p)
    (j : Fin 3) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (d α κ A ξ : ℝ),
      0 < d ∧ Mesh.Parameters α κ ∧
      1 < A ∧ κ*A*3 < 1 ∧ 0 < ξ ∧ ξ < 1/200 * (α/20) * κ ∧
      let V := trajectory ν k hk d α κ A
      let R := Pair.Physical.value (Mesh.Grid.Window.standard k hk) (Mesh.Grid.heights k d)
        k ((by norm_num : (1:ℝ) ≤ 4).trans hk) A j
      Discrete.Common.TensorWindow V ξ ∧
      ContinuousOn R (clusterLaws ν S p) ∧
      ∃ (U : Template (signal V)) (t₀ K : ℝ),
        Table V U α κ ξ t₀ K ∧
        (∀ u, U.X u = Discrete.vector (spacing u) (V u) j) ∧
        Signal (law ν S (probeUnit ν S p) ∘ spacing) (primaryLaws ν S p) (signal V) t₀ K ∧
        (∀ {μ : FieldLaw 2} {t : ℕ → ℝ}, Tendsto t atTop atTop →
          Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 μ) →
          Tendsto (raw ν V j ∘ t) atTop (𝓝 (R μ))) ∧
        ((∀ Q ∈ F, HasDivergence.{u} R p Q) → F ⊆ primaryLaws ν S p) := by
  obtain ⟨k,hk,d,α,κ,A,ξ,hd,hκ,hA,hsmall,hξ,hξ',hwin,hselect⟩ := Pair.Physical.primary hν
  obtain ⟨U,K,hU,_,hselect⟩ := hselect j
  obtain ⟨_,_,htables⟩ := hselect hS hp
  obtain ⟨t₀,htable,hsignal,_,hc,hz,hread⟩ := htables.exists
  refine ⟨k,hk,d,α,κ,A,ξ,hd,hκ,hA,hsmall,hξ,hξ',hwin,hc,U,t₀,K,htable,hU,hsignal,hread,?_⟩
  exact quiet_subset hν hS hp hb ht hc hz
    (fun P hP => primary_in_orbit hν hS hp hb ht hP hm hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
