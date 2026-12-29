module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Probe

/-! The same quiet set is used for the local motion estimate and for
the angular calibration. The resulting bound is on the physical
lattice reading, including its actual field normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate Orbit
open Discrete (signal vector)
open Peak Peak.Wall Peak.Curvature
open Speed (spacing)
open Set
open scoped Topology

variable {ν : Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest} {F O : Set (FieldLaw 2)}
    {m : FieldLaw 2 → ℝ} {t₀ K α κ ξ z c C γ D ν₀ : ℝ}
    {V : ℝ → Discrete.Raw} {T : Template (signal V)}
    {f : ℝ × ℝ → ℝ} {gate : ℕ → ℝ}

theorem fixed_shift (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hF : F ⊆ primaryLaws ν S p) :
    FixedShift (law ν S (probeUnit ν S p) ∘ spacing) F :=
  fun t ht Q hQ => primary_shift hν hS hp t ht Q (hF hQ)

theorem local_signal {Y : ℝ → FieldLaw 2}
    (h : Signal Y (primaryLaws ν S p) (signal V) t₀ K) (hF : F ⊆ primaryLaws ν S p) :
    Signal Y F (signal V) t₀ K :=
  ⟨h.nonneg,h.bound,fun t ht Q hQ => h.vanish t ht Q (hF hQ)⟩

theorem step (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : Table V T α κ ξ t₀ K) (j : Fin 3) (hj : ∀ s, T.X s = vector (spacing s) (V s) j)
    (hs : Signal (law ν S (probeUnit ν S p) ∘ spacing) (primaryLaws ν S p) (signal V) t₀ K)
    (ha : Window.Angle f z c gate (Window.lossRate C γ))
    (hγ : 0 < γ) (hD : 0 ≤ D) (hDc : 16 ≤ D*c)
    (hB : Equator.Quiet.Bounded (Window.table f z))
    (hq : Equator.Quiet (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table f z) gate (Equator.Quiet.width D) F m)
    (hc : IsCompact F) (hF : F ⊆ primaryLaws ν S p)
    (hO : ∀ P ∈ F, O ∈ 𝓝 P)
    (A : Peak.Curvature.Chart (law ν S (probeUnit ν S p) ∘ spacing) F O m)
    (hβ : A.β < ξ) (w : Cutoff) (h₀ : 0 < ν₀)
    (hb : Balanced ν T (law ν S (probeUnit ν S p) ∘ spacing) F t₀ A.β)
    (M : Exchange.Motion A w (local_signal hs hF) (fixed_shift hν hS hp hF) h₀)
    (hm :
      let E := A.correction w (local_signal hs hF) (fixed_shift hν hS hp hF) h₀
      ∀ x : ℕ → Sample, (∀ i, Sample.Valid E (x i)) →
      Tendsto (Sample.depth ∘ x) atTop atTop → Tendsto (Sample.ν ∘ x) atTop (𝓝 0) →
      ∀ P ∈ F, Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (x i).j)) atTop (𝓝 P) →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (U B d : ℝ) (I : ℝ → ℝ),
        9 * B ^ 2 ≤ 18 * U ^ 2 ∧ Pairing I d U ∧
        (∀ t ∈ Ioc (0:ℝ) 1, ∀ s > 0, Tendsto (fun i => M.identity.quotient (x (k i)) t s)
          atTop (𝓝 (Peak.Curvature.response I d s))) ∧
        ∀ ε > 0, ∀ᶠ i in atTop, Shell.mirror ν (T.X (x (k i)).j) (terminal (x (k i)).j) ≤
          (B + ε) * Sample.size E (x (k i))) :
    clusterLaws ν S p = F ∧ Measured ν S p ∧
      Global (clusterLaws ν S p) (timeAct p) m (signal V) t₀ ∧
      Summable (fun n : ℕ => raw ν V j n) := by
  have ht := probe_trajectory hν hS hp
  obtain ⟨d⟩ := field_gauge hc
  obtain ⟨U,hu,hf,_,E,_,_,_,_,_,he⟩ :=
    h.visit hν Current.bounded_twist d ht hO M.identity hβ hb hm
  have hn (P) (hP : P ∈ F) := hu.mem_nhds (hf hP)
  obtain ⟨hw,htb⟩ := Equator.Quiet.tables ha hγ hD hDc
  obtain ⟨q,hl⟩ := Equator.Quiet.level hB hw htb ht hq hn he.increment.nondecreasing
  have hsub : clusterLaws ν S p ⊆ F := fun P hP => (hl.identify ht hq P hP).1
  have hg := Equator.Quiet.global_of_angle ha hγ hD hDc hB ht hq
    (hF.trans (primary_fixed hν hS hp)) hn he
  exact ⟨Subset.antisymm hsub (fun _ hP => (hF hP).1),
    (measured_iff hν hS hp).mpr (fun _ hP => (hF (hsub hP)).2),hg,
    (h.pair_iff hν one_pos j hj).mpr (hg.envelope one_pos one_pos)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
