module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Passive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Divergence.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Filtration

/-!
# The two annular tests of an invisible spin-two multiplet

Use the exact reflected spectator in the joint family. The first
moment reads the plane rotation. The second is evaluated by a fixed
lattice sweep, independently of the collision radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Multiple.Expansion.Window.Table (ringRegion ring_compact ringRegion_neg)
open Grading (Action)
open Tier.Ward (Velocity)
open Stress.Collision
open Tower.Charge (Isolates Adjoins charge Empty)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ κ : Fin 3 × Fin 3 → ι} {b : ι} {ρ : E → ι} {F : Fin 3 → Fin 3 → E}
    {r t : ℝ} {g : RealTest} {u : Point 2}

open Construction.Response (mesh mesh_vanishing)

theorem oriented_symmetric (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (hk : ∀ i j, (Y (κ (i,j))).X = (Y (κ (j,i))).X)
    (ht : t ≠ 0) (ht' : |t| ≤ 1)
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion) :
    SymmetricTail (moment (oriented H τ κ b t) g) := by
  intro a j k l
  refine integral_congr_ae (.of_forall fun u => Finset.sum_congr rfl fun i _ => ?_)
  by_cases hu : u ∈ ringRegion
  · have hd := ring_distinct ht ht' hu
    have hw := Compact.representatives (mesh_vanishing.comp hn)
      (![t • u,0,axis 2] : Config 2 3)
    have he : H 3 ![τ (i,j),κ (k,l),b] ![t • u,0,axis 2] =
        H 3 ![τ (i,j),κ (l,k),b] ![t • u,0,axis 2] := by
      refine tendsto_nhds_unique_of_eventuallyEq (hj.tendsto _ hd hw)
        (hj.tendsto _ hd hw) (.of_forall fun n => ?_)
      dsimp only [PointSource.reading]
      congr 1
      funext e
      fin_cases e
      · rfl
      · exact congrFun (hk k l) n
      · rfl
    rw [oriented,oriented,he]
  have hz : wardPartial ℝ i g u = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hu (hcut i h))
  rw [hz,mul_zero,mul_zero,mul_zero]

private theorem accuracy_le (n : ℕ) : Tower.accuracy n ≤ 1 := by
  rw [Tower.accuracy,div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

private theorem accuracy_limit : Tendsto Tower.accuracy atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Tower.accuracy_zero,.of_forall Tower.accuracy_pos⟩

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {c : Part}

open Tower.Charge (Realization)


theorem angular_of_shift (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (Q : Realization P Δ B) (x : P.carrier) (hx : Tier.Aligned Q.symmetry.J c x)
    {U : Fin 3 → Fin 3 → P.carrier}
    (hu : Multiplet Q.action (Tier.sector Q.action (P.quotient.space 3) 4 3) U)
    (hshift : ∀ i j, ShiftLimit Q.kernel Q.stress (Q.point (U i j)) (Q.point x)) :
    Nonempty (Angular ν z Δ B (Tower.reflected (P.quotient.source x))
      Q.action (P.quotient.plane 1) x U) := by
  obtain ⟨g,hg,hcut,h₀,h₁⟩ := exists_cut
  let y := Q.point (Q.symmetry.act (Tower.Motion.coord 2) x)
  let ρ : P.carrier → Q.Label := fun a => Q.point a
  let J := fun s : Fin 3 × Fin 3 => ρ (U s.1 s.2)
  let D := fun n => oriented Q.kernel Q.stress J y (Tower.accuracy n)
  let G := fun n => oriented Q.kernel J Q.stress y (-(Tower.accuracy n))
  have hy : (Q.source y).X = (Tower.reflected (P.quotient.source x)).X :=
    reflected_point Q.symmetry Q.point_eq x
  have hn := Q.readings.growing
  have htest (n : ℕ) : |Tower.accuracy n| ≤ 1 := by
    rw [abs_of_pos (Tower.accuracy_pos n)]
    exact accuracy_le n
  have htest' (n : ℕ) : |-(Tower.accuracy n)| ≤ 1 := by rw [abs_neg]; exact htest n
  have hd : ∀ᶠ n in atTop, Testable (D n) := .of_forall fun n =>
    oriented_testable Q.joint (Tower.accuracy_pos n).ne' (htest n)
  have hv : ∀ᶠ n in atTop, Testable (G n) := .of_forall fun n =>
    oriented_testable Q.joint (neg_ne_zero.mpr (Tower.accuracy_pos n).ne') (htest' n)
  have he : Empty Q.kernel J :=
    empty_of_filtration Q.filtration Q.secant Q.joint Q.degree Q.point_eq hu
  have hclose : Close (fun n => exchange (D n)) G :=
    close_of_shift Q.joint hn accuracy_limit (fun i j =>
      ShiftLimit.reflect Q.readings Q.joint Q.degree Q.point_eq hx (hshift i j))
  refine ⟨fun n => moment (D n) g, fun n => moment (G n) g, ?_, ?_, ?_, ?_, ?_⟩

  · intro n
    apply oriented_symmetric Q.joint hn _ (Tower.accuracy_pos n).ne' (htest n) hcut
    intro a b
    unfold J
    rw [hu.symmetric a b]
  · intro n
    apply oriented_symmetric Q.joint hn _ (neg_ne_zero.mpr (Tower.accuracy_pos n).ne')
      (htest' n) hcut
    intro a b
    rw [Q.stress_eq,Q.stress_eq, show Insertion.pair (a,b) = Insertion.pair (b,a) by
      simp [Insertion.pair,add_comm]]
  · have hwd : Weak atTop D := oriented_weak Q.empty (.of_forall fun n =>
      ⟨(Tower.accuracy_pos n).ne',htest n⟩)
    have hwg : Weak atTop G := oriented_weak he (.of_forall fun n =>
      ⟨neg_ne_zero.mpr (Tower.accuracy_pos n).ne',htest' n⟩)
    exact hclose.balance hd hv hwd hwg hcut
  · intro k l
    refine rotation_limit hd hcut (tendsto_const_nhds.congr fun n => ?_)
    have hh := active_torque Q.readings Q.joint (fun x : P.carrier => Q.point_eq x)
      Q.adjoins hg h₀ h₁ U x hy (Tower.accuracy_pos n) (accuracy_le n) 0 1 k l
    unfold D J
    rw [oriented_direct (Tower.accuracy_pos n)]
    exact hh.symm
  · intro R hR k l
    have hdeg (s) : (Q.source (J s)).Degree 3 := by
      rw [PointSource.Degree, show J s = Q.point (U s.1 s.2) from rfl, Q.point_eq]
      exact (hu.closed s.1 s.2).1
    have hquiet (s) : (Q.source (J s)).Invisible ν (magneticTests z) := by
      rw [PointSource.Invisible, show J s = Q.point (U s.1 s.2) from rfl, Q.point_eq]
      exact P.invisible _
    obtain ⟨T,hT⟩ := passive_torque Q.matched P.free hS h Q.readings.twist hn Q.schedule
      Q.joint Q.spin_eq Q.stress_eq Q.mirror_eq hdeg hquiet he hy hg h₀ h₁ hR k l
    exact ⟨T,rotation_limit hv hcut (tendsto_const_nhds.congr fun n =>
      (hT _ (neg_ne_zero.mpr (Tower.accuracy_pos n).ne') (htest' n)).symm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
