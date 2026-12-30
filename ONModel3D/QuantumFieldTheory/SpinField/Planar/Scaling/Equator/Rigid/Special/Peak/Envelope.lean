module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Centre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Series

/-! The peak criterion on the physical family of quiet centres. The
same envelope controls every separating observation and every positive
logarithmic step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate Orbit
open Discrete (signal vector)
open Peak Peak.Wall Peak.Curvature Set
open Speed (spacing)
open Loop.Time (Ready)
open Equator.Quiet.Level (Sourced part)
open scoped Topology

variable {ν : Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest} {O : Set (FieldLaw 2)}
    {t₀ K α κ ξ a b z C γ ν₀ η : ℝ} {gate : ℕ → ℝ}
    {V : ℝ → Discrete.Raw} {T : Template (signal V)}

theorem step_of_centres (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : Table V T α κ ξ t₀ K) (j : Fin 3) (hj : ∀ s, T.X s = vector (spacing s) (V s) j)
    (hs : Signal (law ν S (probeUnit ν S p) ∘ spacing) (primaryLaws ν S p) (signal V) t₀ K)
    (hη : 0 < η)
    (hv : ∀ ρ : ℝ, 0 ≤ ρ → ρ < η → ∀ β : ℝ, β < ξ → ∀ i : Separate.Test,
      Speed.Bound (Speed.exponential (signal V) t₀ ρ) β (measurement ν S p i ∘ spacing))
    (hr : Ready (Plane.entropy ν) a b z gate C γ)
    (hl : ∃ f : ℝ × ℝ → ℝ, Loop.Weight f ∧ 0 ≤ f ∧ tsupport f ⊆ Loop.patch ∧
      ∀ P ∈ primaryLaws ν S p, Sourced hν hS hp P f)
    (hw : ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ P ∈ quietLaws ν S p a b z gate,
      Tendsto ((law ν S (probeUnit ν S p) ∘ spacing) ∘ s) atTop (𝓝 P) →
      ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ Nonempty (Width.Model U (terminal ∘ s)))
    (hO : ∀ P ∈ quietLaws ν S p a b z gate, O ∈ 𝓝 P)
    (A : Peak.Curvature.Chart (law ν S (probeUnit ν S p) ∘ spacing)
      (quietLaws ν S p a b z gate) O (fun P => -part hν hS hp P))
    (hβ : A.β < ξ) (w : Cutoff) (h₀ : 0 < ν₀) :
    let F := quietLaws ν S p a b z gate
    let hF := (quiet_family hν hS hp hr).2.2
    ∀ M : Exchange.Motion A w (local_signal hs hF) (fixed_shift hν hS hp hF) h₀,
      (let E := A.correction w (local_signal hs hF) (fixed_shift hν hS hp hF) h₀
       ∀ x : ℕ → Sample, (∀ i, Sample.Valid E (x i)) →
       Tendsto (Sample.depth ∘ x) atTop atTop → Tendsto (Sample.ν ∘ x) atTop (𝓝 0) →
       ∀ P ∈ F, Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (x i).j)) atTop (𝓝 P) →
       ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (U B d : ℝ) (I : ℝ → ℝ),
         9 * B ^ 2 ≤ 18 * U ^ 2 ∧ Pairing I d U ∧
         (∀ t ∈ Ioc (0:ℝ) 1, ∀ s > 0, Tendsto (fun i => M.identity.quotient (x (k i)) t s)
           atTop (𝓝 (Peak.Curvature.response I d s))) ∧
         ∀ ε > 0, ∀ᶠ i in atTop, Shell.mirror ν (T.X (x (k i)).j) (terminal (x (k i)).j) ≤
           (B + ε) * Sample.size E (x (k i))) →
      clusterLaws ν S p = F ∧ Measured ν S p ∧ Summable (fun n : ℕ => raw ν V j n) ∧
        Global (clusterLaws ν S p) (timeAct p) (fun P => -part hν hS hp P) (signal V) t₀ ∧
        ∃ H : ℝ → ℝ, (∀ ℓ > (0:ℝ), Speed.Envelope H ℓ) ∧
          (∀ i, Speed.Bound H A.β (measurement ν S p i ∘ spacing)) ∧
          ∀ i s₀ ℓ, 0 < ℓ → Summable (fun n : ℕ =>
            let g := measurement ν S p i ∘ spacing
            (g (Speed.time s₀ ℓ (n+1)) - g (Speed.time s₀ ℓ n))^2) := by
  intro F hF M hm
  obtain ⟨f,hf,hn,hp',hsourced⟩ := hl
  have hq := Equator.Quiet.Level.quiet_of_table hν hS hp hr hf hn hp' hF hsourced
  have hc := (quiet_family hν hS hp hr).2.1
  have hwidth := Width.balanced_of_system hν h A.power hβ hw
  obtain ⟨he,hw',hg,hsum⟩ := step hν hS hp h j hj hs hr.angle hr.rate.1
    (by norm_num : 0 ≤ (2048 : ℝ)) (by norm_num) hr.bounded hq hc hF hO A hβ w h₀ hwidth M hm
  have hρ := half_pos hη
  have hb := hv (η/2) hρ.le (half_lt_self hη) A.β hβ
  exact ⟨he,hw',hsum,hg,_,fun _ hℓ => hg.envelope hρ hℓ,hb,fun i s₀ _ hℓ =>
    Speed.Depth.step_square (hg.envelope hρ hℓ) (hb i) s₀ hℓ A.power⟩
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
