module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Record

/-! Construct actual layers from the raw periodic response, its analytic correction and letter displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Filter Module Asymptotics Meet Selection.Path Selection.Path.Series
open Residue (ReferenceData Observations)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {h : X → H} {l : Filter ℕ} {w ε : ℕ → ℝ}
    {Λ : Type*} {read : Λ → X} {channel : Λ → Λ}
    {raw : Family ℕ X V} {u : Family ℕ X X}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : V → G →L[ℝ] U} {M : V → G →L[ℝ] G} {C : V → G →L[ℝ] V}
    {t : FormalMultilinearSeries ℝ V (G →L[ℝ] U)}
    {m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)}
    {c : FormalMultilinearSeries ℝ V (G →L[ℝ] V)}
    {R : Family ℕ X (X →L[ℝ] G)} {d : ℕ → X}

open Move Secant

/-- The signed analytic correction is evaluated on the original table. -/
def multiplier (o : V) (c : FormalMultilinearSeries ℝ V (G →L[ℝ] V))
    (raw : Family ℕ X V) (R : Family ℕ X (X →L[ℝ] G)) : Family ℕ X (X →L[ℝ] V) :=
  atTable c o raw ⋄ R

def position (S : ReferenceData X E V U T)
    (c : FormalMultilinearSeries ℝ V (G →L[ℝ] V))
    (raw : Family ℕ X V) (R : Family ℕ X (X →L[ℝ] G)) (u : Family ℕ X X) : ℕ → E :=
  measure S.detector (S.Z 0) (adjust raw (multiplier (S.Z 0) c raw R) u)

omit [FiniteDimensional ℝ X] in
theorem multiplier_adjacent [CompleteSpace V] {o : V}
    (hc : HasFPowerSeriesAt C c o) (hp : BoundedCoeff l raw)
    (ho : Tendsto (fun n => origin (raw n)) l (𝓝 o))
    (hR : BoundedCoeff l R) (hw : Tendsto w l (𝓝 0)) (hd : d =O[l] w)
    (hp' : Adjacent l w d raw) (hR' : Adjacent l w d R) :
    BoundedCoeff l (multiplier o c raw R) ∧ Adjacent l w d (multiplier o c raw R) := by
  have hq := (Evaluates.field hc hp ho hw).bounded
  exact ⟨chain_bounded hq hR, (hp'.field hc hp ho hw hd).chain hR' hq hR hw hd⟩

variable [CompleteSpace V] [CompleteSpace U] [CompleteSpace G]

theorem step (ho : Observations l b F w h S.Z read channel raw u)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0) (hJ : Function.Injective S.jacobian)
    (hw : PositiveScale l w) (he : ∀ᶠ n in l, origin (u n) = d n)
    (h₀ : d =O[l] w)
    (hl : ∃ k > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → k * w n ≤ ‖d n‖)
    (hu : BoundedCoeff l u) (hR : BoundedCoeff l R)
    (hs : Adjacent l w d raw) (hs' : Adjacent l w d u) (hsR : Adjacent l w d R)
    (hc : HasFPowerSeriesAt C c (S.Z 0))
    (ht : HasFPowerSeriesAt A t (S.Z 0)) (hm : HasFPowerSeriesAt M m (S.Z 0))
    (hW : AnalyticAt ℝ S.W (S.Z 0)) (hD : AnalyticAt ℝ S.D (S.Z 0))
    (hj : ∀ᶠ v in 𝓝 (S.Z 0), (S.W v).comp (S.P.comp (A v)) = A v ∧
      (S.D v).comp (S.P.comp (A v)) = (S.P.comp (A v)).comp (M v))
    (hr : Modulo l w u (derivative (Move.read S.L raw) +
        (fixed X S.L ⋄ multiplier (S.Z 0) c raw R) ⋄ derivative u)
      (atTable t (S.Z 0) raw ⋄ R))
    (hL : Modulo l w u (R ⋄ (identity ℕ X X + derivative u))
      ((identity ℕ X G + atTable m (S.Z 0) raw) ⋄ R))
    {op : Operator E T} (hb : ∃ K, op.Bounds K)
    (hcomp : ∀ᶠ z in 𝓝 (S.Z 0), S.Compatible op z) :
    Nonempty (Residue.Layer S b F h l (position S c raw R u) w ε X Λ) := by
  have ht₀ := (ho.finite.first hz hd hZ 0).1
  have hu₀ := h₀.congr' (he.mono fun _ hi => hi.symm) EventuallyEq.rfl
  obtain ⟨ha,ha'⟩ := multiplier_adjacent hc ho.bounded ht₀ hR hw.zero h₀ hs hsR
  have hq := adjust_bounded ho.bounded ha hu
  have hf := adjust_factor (p := raw) (u := u) ha hw
  have hv := factor_iff.mpr ⟨_,hf⟩
  have hq' := hs.adjust ha' hs' ha hu hw.zero h₀
  obtain ⟨f,hf',hstep,hf₀⟩ := hq'.step S.detector (S.Z 0) hq hu hw h₀ he
  obtain ⟨p,hp⟩ := hW
  obtain ⟨q,hq''⟩ := hD
  obtain ⟨h₁,h₂⟩ := raw_control S.P S.L ht hm hp hq'' hj hq ho.bounded hu hR hf'
    ht₀ hw hu₀ hf hstep hr hL
  refine ⟨⟨read,channel,raw,u,ho,hu,_,hq,hv,Eventually.of_forall (fun _ => rfl),
    Layer.column ho hz hd hZ hw.zero hv hJ, f,Eventually.of_forall hf₀,hf',hstep,
    d,LinearMap.id,fun _ _ h => h,hu₀,hl,?_,op,hb,hcomp,p,q,hp,hq'',h₁,h₂⟩⟩
  intro η hη
  filter_upwards [he,hw.pos] with n hn hn' _
  rw [LinearMap.id_apply,hn,sub_self,norm_zero]
  exact (mul_pos hη hn').le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end
