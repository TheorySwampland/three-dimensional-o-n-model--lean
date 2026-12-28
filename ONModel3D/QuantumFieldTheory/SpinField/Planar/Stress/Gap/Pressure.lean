module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Cancel

/-!
# Eliminating a residual two-insertion constant by annular pressure

The longitudinal profile is chosen after fixing the pressure tolerance.
The four weights are independent of this choice. The first insertion
is invisible to separated magnetic words and the product has only a
constant remainder. Their two tilted tests vanish at each fixed dose.
The pressure tolerance can now be sent to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m r : ℕ} {X : ℕ → Observable}

open Report (size)

theorem Small.choose_profile (hs : Small ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hv : 0 < v) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∃ w : ℕ → Site → ℝ,
      ∀ᶠ j in atTop, Profile ν D (4 * size v (n j)) (w j) ∧ Mixes (4 * size v (n j)) (w j) ε := by
  classical
  obtain ⟨D,hD,hd⟩ := hs.mixes ht he
  let Good (j) (w : Site → ℝ) :=
    Profile ν D (4 * size v (n j)) w ∧ Mixes (4 * size v (n j)) w ε
  let w (j) := if h : ∃ u, Good j u then h.choose else 0
  have hg : Tendsto (fun j => 4 * size v (n j)) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide)) (Report.size_grows hn hv)
  refine ⟨D,hD,w,?_⟩
  filter_upwards [hg.eventually hd] with j hj
  have hh : ∃ u, Good j u := hj
  rw [show w j = hh.choose from dite_eq_left hh]
  exact hh.choose_spec

variable {U V : PointSource n} {x : ℕ → Site} {y : Point 2} {c : ℝ}

theorem Small.zero (hs : Small ν) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hu : U.Degree 3) (hv : V.Degree 3)
    (hi : U.Singlet) (h₀ : U.Invisible ν (magneticTests z)) (hy : y ≠ 0)
    (hx : Tendsto (fun j => position (mesh (n j)) (x j)) atTop (𝓝 y))
    (hp : PairFactor ν z U V x y c) : c = 0 := by
  obtain ⟨v,C,hv,hC,hsep,hfr⟩ := frames_at_scale hν ht hn hu hv hi hy hx
  let Y (j) : Observable := fun σ => V.X j (moveSpin (x j) σ)
  have hY (j) : IsBoundedObservable (Y j) := (V.bounded j).translate _
  let Z (j) := residual (U.X j) (Y j) c
  have h₁ : QuietWeight ν z n v U.X (C^2) :=
    ⟨U.bounded, by positivity, hfr.mono fun _ hh => hh.some.single_bound,
      vanishing_single h₀ hn hv⟩
  have h₂ : QuietWeight ν z n v Z ((1+|c|)*C^2) :=
    ⟨fun j => bounded_residual (U.bounded _) (hY j) c, by positivity,
      hfr.mono fun j hh => hh.some.residual_bound (hY j) c, vanishing_pair hp hn hv hsep⟩
  have hbound (ε : ℝ) (he : 0 < ε) : |c| ≤ (1+C^2)*(C*C*ε) := by
    obtain ⟨D,hD,w,hw⟩ := hs.choose_profile ht hn hv he
    have hprof := hw.mono fun _ h => h.1
    have ha := h₁.exponential hν hS h hn hv hD hprof
    have hb := h₂.exponential hν hS h hn hv hD hprof
    have hh := (hb.abs.add (ha.abs.const_mul (C^2))).add_const ((1+C^2)*(C*C*ε))
    rw [abs_zero, mul_zero, add_zero, zero_add] at hh
    refine ge_of_tendsto hh ?_
    filter_upwards [hw,hfr] with j hj hf
    exact hf.some.constant_le hν hC he.le (hY j) hj.1.1 hj.2 c
  have hl : Tendsto (fun ε => (1+C^2)*(C*C*ε)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using (hh.const_mul (C*C)).const_mul (1+C^2)
  exact abs_nonpos_iff.mp (ge_of_tendsto hl
    ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).mono hbound))

theorem Small.pairTest (hs : Small ν) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    PairTest ν z :=
  fun _ hn _ _ hu hv hi _ h₀ _ _ hy hx _ hp =>
    hs.zero hν hS h ht hn hu hv hi h₀ hy hx hp

theorem SmallSoft.pairTest (hs : SmallSoft ν) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) : PairTest ν z :=
  (Small.of_soft hs).pairTest hν hS h ht

theorem Criterion.pairTest (hc : Criterion ν) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) : PairTest ν z :=
  (hc.small hν hS h).pairTest hν hS h ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
