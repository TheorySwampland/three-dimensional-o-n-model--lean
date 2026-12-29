module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Position.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Annulus.Geometry

/-! The supplied charts give the four-hole drawings, their refinements and the annular resets. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code Refinement)
open UniqueCFT.Entropy.PulseWord.Algebra (join)
open Light.Symmetry (Frames remote)
open Contact (openSquare)

variable {μ : FieldLaw 2}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {j : space μ →ₗᵢ[ℂ] H}

private theorem parted_outer {ι : Type} {T : ι → Tile} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {I : Set ι} {k : ι}
    (h : Parted (fun i => closure (T i).large) I k) :
    Parted (fun i => closure (((T i).halo).outer t)) I k := by
  obtain ⟨a,b,hl,hf⟩ := h
  exact ⟨a,b,fun i hi => (((T i).bounds ht).2.2.trans subset_closure).trans (hl i hi),
    (((T k).bounds ht).2.2.trans subset_closure).trans hf⟩

private theorem exists_refinement {h : Fin 4 → Set ℂ} {A B : Set ℂ} {h' : Fin 5 → Set ℂ}
    (hh : h' = divide h A B) (s : Sector Ω M D j) (m : Many Ω M D j h) (m' : Many Ω M D j h')
    (hopen : ∀ i, IsOpen (h i)) (hne : ∀ i, (h i).Nonempty) (hAo : IsOpen A) (hAn : A.Nonempty)
    (hA : A ⊆ h 0) (hB : B ⊆ h 0) (hd : Disjoint (closure A) (closure B))
    (P : ∀ i, Pairing Ω M D j (h i) (others h i)) :
    ∃ R : Refinement (m.K.chart m.E m.measurable) (m'.K.chart m'.E m'.measurable) parts,
      R.toRecords.Agrees m.e m'.e := by
  subst hh
  obtain ⟨r,hc,hr⟩ := m.exists_refine m' s hA hB hd
  obtain ⟨R,_,hR⟩ := r.refine_of_sides m.e m'.e
    (m.refine_sides m' s (hopen 1) (hne 1) hAo hAn hA r hr)
    (m.refine_outer m' s hopen hne hAo hAn hA P r hc hr)
  exact ⟨R,hR⟩

private theorem four (S : Supply Ω M D j) (s : Sector Ω M D j) (r : ℝ) (hr : 0 < r) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ d : Drawing Ω M j D (fun i => (big r hr i).halo) t, Sections d.q ∧
      ∀ (i k : ℕ) (high : Bool), closure (basis i).large ⊆ openSquare 0 (2*r) →
        closure (basis k).large ⊆ openSquare 0 (2*r) → (basis i).Before high (basis k) →
        Nonempty (Fine d (basis i) (basis k) high) := by
  obtain ⟨t,ht,hs⟩ := Halo.simultaneous (K := Option (ℕ × ℕ)) (I := fun o => Fin (o.elim 4 fun _ => 5)) μ
    (fun o => match o with
      | none => fun i => (big r hr i).halo
      | some p => fun i => (cut r hr (basis p.1) (basis p.2) i).halo)
  have hv := big_valid r hr ht (hs none)
  obtain ⟨m⟩ := S.many s hv
  refine ⟨t,ht,m.drawing,m.sections s fun I hI hIc => S.slices s hv m hI hIc fun k hk =>
    parted_outer ht (big_parted r hr hk),?_⟩
  intro i k high hi hk hik
  have hv' := cut_valid r hr hi hk hik ht (hs (some (i,k)))
  obtain ⟨m'⟩ := S.many s hv'
  have hsub (Q : Tile) (hQ : closure Q.large ⊆ openSquare 0 (2*r)) :
      Q.halo.hole t ⊆ ((big r hr 0).halo).hole t := by
    have h₁ : Q.halo.hole t ⊆ Q.large := subset_closure.trans ((Q.bounds ht).2.1.trans
      (subset_closure.trans (Q.bounds ht).2.2))
    exact h₁.trans (subset_closure.trans (hQ.trans (subset_closure.trans ((big r hr 0).bounds ht).1)))
  have hh : (fun l => ((cut r hr (basis i) (basis k) l).halo).hole t) =
      divide (fun l => ((big r hr l).halo).hole t) ((basis i).halo.hole t) ((basis k).halo.hole t) := by
    funext l
    fin_cases l <;> rfl
  have hd : Disjoint (closure ((basis i).halo.hole t)) (closure ((basis k).halo.hole t)) :=
    hv'.disjoint (i := 0) (j := 1) (by decide)
  obtain ⟨R,hR⟩ := exists_refinement hh s m m' (fun l => ((big r hr l).halo).hole_open t) hv.inhabited
    ((basis i).halo.hole_open t) (hv'.inhabited 0) (hsub _ hi) (hsub _ hk) hd fun l => (S.pairing hv l).some
  refine ⟨⟨m'.drawing,S.slices s hv' m' ?_ ?_ fun l hl => parted_outer ht (cut_parted r hr hi hk hik hl),R,hR⟩⟩
  · exact ⟨0,by cases high <;> simp [splitPair]⟩
  · exact ⟨1,by cases high <;> simp [splitPair]⟩

/-- The exterior records of an annular hole split between a square and the frame exterior. -/
@[expose] def Splits (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H)
    (j : space μ →ₗᵢ[ℂ] H) : Prop :=
  ∀ {Y : Set ℂ} {z : ℂ} {r b d R : ℝ}, 0 < r → 0 < b → d ≤ b → r ≤ R →
    closure (openSquare z b) ⊆ openSquare 0 r → closure (openSquare 0 R) \ openSquare z d ⊆ Y →
    ∀ {E : Set (Field 2)}, MeasurableSet[outside μ Y] E → ∀ {X : H →L[ℂ] H}, X ∈ (M Y).commutant →
      Marks j E (X Ω) → X ∈ join (M (openSquare z b)) (remote M D r)

private theorem ring (S : Supply Ω M D j) (hsplit : Splits Ω M D j) (r : ℝ) (z : ℂ) (a b : ℝ)
    (hr : 0 < r) (ha : 0 < a) (hab : a < b) (hz : closure (openSquare z b) ⊆ openSquare 0 r) :
    Nonempty (Ring Ω M j D r z a b) := by
  obtain ⟨g,t,c,d,R,hv,hac,hcd,hdb,hrR,_,h₀,h₁,o₀,o₁⟩ := annular_geometry μ hr ha hab hz
  let N : Fin 2 → Set ℂ := ![openSquare z c,openSquare 0 (2*r) \ closure (openSquare z c)]
  have hN (i : Fin 2) : IsOpen (N i) ∧ closure ((g i).outer t) ⊆ N i := by
    fin_cases i
    · exact ⟨Contact.openSquare_open _ _,o₀⟩
    · exact ⟨(Contact.openSquare_open _ _).sdiff isClosed_closure,o₁⟩
  obtain ⟨X,Y,hX,hY,bX,bY,hXc,hYc,hd,hXN,hYN⟩ := hv.windows {0} N hN
  have hcomp (h : Fin 2 → Set ℂ) : group h {0}ᶜ = h 1 := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp hw
      have he : i = 1 := by
        fin_cases i
        · exact (hi rfl).elim
        · rfl
      exact he ▸ hw
    · intro hw
      exact mem_iUnion₂.mpr ⟨1,by simp,hw⟩
  rw [group_singleton] at hXN
  rw [hcomp] at hYN
  have hP := S.resets g t hv {0} (singleton_nonempty 0) ⟨1,by simp⟩ X Y hX hY bX bY hXc hYc hd
  rw [group_singleton,hcomp] at hP
  obtain ⟨P⟩ := hP
  have hsq {u v : ℝ} (w : ℂ) (h : u ≤ v) : openSquare w u ⊆ openSquare w v := fun x hx =>
    ⟨hx.1.trans_le h,hx.2.trans_le h⟩
  have hinner : openSquare z c ⊆ openSquare 0 (2*r) :=
    (hsq z (hcd.trans hdb).le).trans (subset_closure.trans (hz.trans (hsq 0 (by linarith only [hr]))))
  refine ⟨{
    g := g
    t := t
    d := {
      q := P.q
      e := P.e
      multipliers := P.multipliers
      remote := fun i k hik s hs => by
        fin_cases i <;> fin_cases k
        · exact (hik rfl).elim
        · exact P.first s hs
        · exact P.second s hs
        · exact (hik rfl).elim }
    X := X
    Y := Y
    resets := ⟨P.T,P.base,P.slot_first,P.slot_second,P.left,P.right,P.acts_left,P.acts_right,P.compatible⟩
    inner := subset_closure.trans h₀
    open_left := hX
    open_right := hY
    apart := disjoint_left.mpr fun w hw hw' => (hYN hw').2 (subset_closure (hXN hw))
    inside := ⟨hXN.trans hinner,fun w hw => (hYN hw).1⟩
    splits := fun s hs => ?_ }⟩
  have hle : outside μ (⋃ k, ![(g 0).hole t,(g 1).hole t] k) ≤ outside μ (others ![(g 0).hole t,(g 1).hole t] 0) :=
    Planar.Recovery.Plane.Footprint.J_mono (compl_subset_compl.mpr (closure_mono
      (iUnion₂_subset fun k _ => subset_iUnion _ k)))
  have hm := ((P.record.measurable_c.mono hle le_rfl).prodMk (P.record.measurable_x 0)) hs
  rw [others_zero] at hm
  exact hsplit hr (ha.trans hab) hdb.le hrR.le hz h₁ hm (P.first s hs) (P.record.marks 0 s hs)

/-- Resets, exchange of corners and the annular splitting give all magnetic frames. -/
theorem Supply.frames (S : Supply Ω M D j) (s : Sector Ω M D j) (hsplit : Splits Ω M D j) :
    Frames Ω M j D :=
  frames_of_drawings s.ambient.generated (fun hB hAB => s.ambient.localize hB hAB) s.abelian
    j.isometry.isClosedEmbedding.isClosed_range (four S s) (ring S hsplit)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
