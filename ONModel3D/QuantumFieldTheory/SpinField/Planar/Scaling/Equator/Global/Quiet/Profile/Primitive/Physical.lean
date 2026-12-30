module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Result

/-! Physical scalar at all interior times. Both the comparison between
times and the uniform price estimates use the same lattice readings
and the same visit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Critical Critical.Interaction Filter NonGaussian Set
open Stress.Fixed Stress.Fixed.Construction Mesh
open Rigid.Special.WallFilter
open Selection Selection.Observation.Estimate Selection.Observation.Estimate.Discrete
open Discrete.Change.Coarse (trajectory)
open Speed (spacing)
open Peak.Wall (Table Template)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {F : Set (FieldLaw 2)}
    {k : ℕ} {D α κ A ξ β t₀ K C γ c H b η P c₀ C₀ ρ : ℝ}

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hU : Change.Uniform ν (Grid.gaussian ν k hk D) A C γ c H b)
    (hroot : Change.VaryRoot ν (Grid.gaussian ν k hk D) α κ A C γ c H b)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Root.Nets.Planes ν α) (hη : 0 < η) (hP : 0 < P)
    (hu : Change.Rigid.More.Uniform 0 ν (Grid.Window.standard k hk) k D η P)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hρ : 1 < A*ρ) (hv : ReverseMoment ν ρ c₀ C₀)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K) (hβ : 0 < β) (hβξ : β + β < ξ)
    (hf : Available ν S p F 4) :
    let U := trajectory ν k hk D α κ A
    let Y := law ν S (probeUnit ν S p) ∘ spacing
    ∃ (g : Control) (O : Set (FieldLaw 2)), (∀ P ∈ F, O ∈ 𝓝 P) ∧
      ∃ (T J : ℝ) (Z : ℝ → ℝ → ℝ → Observable),
        Family g ν Y O (fun t => vector (spacing t) (U t)) (signal U) t₀ β T Z ∧
        Aligned g ν Y O β T J Z := by
  intro U Y
  have h₀ := (zero_lt_one.trans hA).le
  have hI : Change.Interval U α κ ξ :=
    Change.Uniform.interval (W := Grid.Window.standard k hk) (Y := Grid.heights k D)
      hν hk h₀ hp h.power h.unit h.room hU (hroot.fixed hp)
  have hcurl := initial_curl hν hk hp hA hsize hU hroot hc hr hη hP hu hc₀ hC₀ hρ hv h hβξ
    (by norm_num : (0:ℝ) < 2)
  obtain ⟨g,O,hO,T,Z,hf'⟩ := family hν hk hp h₀ hU hroot h hβ hβξ hf hcurl
  obtain ⟨T',hT,ha⟩ := hf'.align hν h hI hβξ
  exact ⟨g,O,hO,T',_,Z,⟨hf'.access.mono hT,hβ,
    fun L R hL => hf'.primitive L R (hT.trans hL)⟩,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
