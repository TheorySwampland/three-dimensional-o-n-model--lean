module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Initial

/-! The physical trajectory has one scalar primitive for each interior
time of each sufficiently late visit. No choice depends on the rate
of the sample or the position of the outer wall. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Critical Critical.Interaction Filter NonGaussian Set
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter
open Selection Selection.Observation.Estimate Selection.Observation.Estimate.Discrete
open Discrete.Change.Coarse (trajectory)
open Speed (spacing)
open Peak Peak.Curvature
open Peak.Wall (Table Template)
open Real (exp)
open scoped Topology

structure Family (g : Control) (ν : Grid.Law) (Y : ℝ → FieldLaw 2) (O : Set (FieldLaw 2))
    (V : ℝ → Fin 3 → Observable) (b : ℝ → ℝ) (t₀ β T : ℝ)
    (A : ℝ → ℝ → ℝ → Observable) : Prop where
  access : Access g ν Y O T
  power : 0 < β
  primitive : ∀ L R, T ≤ L → (∀ s ∈ Icc L R, Y s ∈ O) →
    ∀ t, g.span/g.c ≤ t-L → g.span/g.c ≤ R-t → ∀ r ∈ Ioc 0 g.c,
      Primitive ν (V t) (exp t) (scale β L R t) g.c g.cost r
        (amplitude b t₀ β r L R t) (A L R t)

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {F : Set (FieldLaw 2)}
    {k : ℕ} {D α κ A ξ β t₀ K C γ c H b : ℝ}

theorem family (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A)
    (hU : Change.Uniform ν (Grid.gaussian ν k hk D) A C γ c H b)
    (hr : Change.VaryRoot ν (Grid.gaussian ν k hk D) α κ A C γ c H b)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K) (hβ : 0 < β) (hβξ : β + β < ξ)
    (hf : Available ν S p F 4)
    (hc : ∀ᶠ t : ℝ in atTop, ∀ L R, Curl (exp t) (scale β L R t)
      (vector (spacing t) (trajectory ν k hk D α κ A t))) :
    let U := trajectory ν k hk D α κ A
    let Y := law ν S (probeUnit ν S p) ∘ spacing
    ∃ (g : Control) (O : Set (FieldLaw 2)), (∀ P ∈ F, O ∈ 𝓝 P) ∧
      ∃ (T : ℝ) (Z : ℝ → ℝ → ℝ → Observable),
        Family g ν Y O (fun t => vector (spacing t) (U t)) (signal U) t₀ β T Z := by
  intro U Y
  obtain ⟨g,hg,O,hO,T,hT⟩ := access hf K
  obtain ⟨T₁,h₁⟩ := step_room g hβ
  obtain ⟨T₂,h₂⟩ := eventually_atTop.mp
    ((initial_price hν hk hp hA hU hr h hβ hβξ).and hc)
  let t₁ := max T (max T₁ T₂)
  have ha := hT.mono (show T ≤ t₁ from le_max_left ..)
  let Q (L R t : ℝ) := t₁ ≤ L ∧ (∀ s ∈ Icc L R, Y s ∈ O) ∧
    g.span/g.c ≤ t-L ∧ g.span/g.c ≤ R-t
  have he (L R t : ℝ) : ∃ Z, Q L R t → ∀ r ∈ Ioc 0 g.c,
      Primitive ν (vector (spacing t) (U t)) (exp t) (scale β L R t) g.c g.cost r
        (amplitude (signal U) t₀ β r L R t) Z := by
    by_cases hq : Q L R t
    · obtain ⟨hL,hY,hl,hu⟩ := hq
      have hn := (div_pos g.span_pos g.rate).le
      have ht : t ∈ Icc L R := ⟨sub_nonneg.mp (hn.trans hl),sub_nonneg.mp (hn.trans hu)⟩
      have ht' := hL.trans ht.1
      have hd := h₁ t ((le_max_of_le_right (le_max_left ..)).trans ht') L R hl hu
      obtain ⟨hV,hc⟩ := h₂ t ((le_max_of_le_right (le_max_right ..)).trans ht')
      have hI : Initial ν (exp t) (scale β L R t) (vector (spacing t) (U t))
          (fun r => amplitude (signal U) t₀ β r L R t) := hV L R
      obtain ⟨Z,hZ⟩ := (ha.data hν hg hβ (fun s _ => signal_nonneg U s) h.cap
        hL hY ht hd hI (hc L R)).construct
      exact ⟨Z,fun _ => hZ⟩
    exact ⟨0,fun h' => False.elim (hq h')⟩
  choose Z hZ using he
  exact ⟨g,O,hO,t₁,Z,ha,hβ,fun L R hL hY t hl hu => hZ L R t ⟨hL,hY,hl,hu⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
